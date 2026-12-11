import PortalTheory.MaterialSpace
import PortalTheory.Chariot
import PortalTheory.Rollercoaster.Path
import Mathlib.Topology.UnitInterval






namespace Portal
open unitInterval




abbrev Slice (X : Type*) {Y : Type*} (t : Y) := {x : X × Y // x.2 = t}

namespace Slice

variable {X : Type*} {Y : Type*}



def proj {t : Y} : Slice X t → X := fun x ↦ x.val.fst
def incl (t : Y) : X → Slice X t := fun x ↦ ⟨(x, t), rfl⟩

theorem proj_incl {t : Y} (x : X) : (incl t x).proj = x := rfl
theorem incl_proj {t : Y} (x : Slice X t) : incl t x.proj = x :=
  Subtype.coe_eq_of_eq_mk (congr_arg (x.1.1, ·) x.2) |>.symm



variable [TopologicalSpace X] [TopologicalSpace Y]


theorem continuous_proj {t : Y} : Continuous (@proj X Y t) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_incl (t : Y) : Continuous (@incl X Y t) :=
  Continuous.prodMk_left t |>.subtype_mk _


def homeomorph {t : Y} : Slice X t ≃ₜ X where
  toFun := proj
  invFun := incl t
  left_inv := incl_proj
  right_inv := proj_incl
  continuous_toFun := continuous_proj
  continuous_invFun := continuous_incl t



open Topology

theorem isEmbedding_proj {t : Y} : IsEmbedding (@proj X Y t) :=
  homeomorph.isEmbedding


theorem isEmbedding_incl (t : Y) : IsEmbedding (@incl X Y t) :=
  homeomorph.symm.isEmbedding


def incl' (t : Y) : X → X × Y := Subtype.val ∘ (@incl X Y t)


theorem isEmbedding_incl' (t : Y) : IsEmbedding (@incl' X Y t) :=
  IsEmbedding.subtypeVal.comp (isEmbedding_incl t)


def sides_at_map_incl' {S : Set (X × Y)} {t : Y} {p : X}
  (a : SidesAt (incl (X := X) t ⁻¹' ((↑) ⁻¹' S)) p) :
    SidesAt S (incl' t p) :=
  ⟨_, a.2 ▸ a.1.map_comm (S := S) (isEmbedding_incl' t)⟩
  --(Slice.isEmbedding_incl' t) a.1


end Slice



variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]



section extrude
variable (Z : Type*) [TopologicalSpace Z]

open Topology in private def extrude : PortalMap X Y → PortalMap (X × Z) (Y × Z)
  | f => ⟨(·.map f id), f.2.prodMap IsOpenEmbedding.id⟩

private theorem extrude_injective [Nonempty Z] : Function.Injective (extrude (X := X) (Y := Y) Z) :=
  fun _ _ h ↦ Subtype.eq <| funext fun y ↦ And.left <| Prod.eq_iff_fst_eq_snd_eq.mp <|
    (congr_fun <| Subtype.mk_eq_mk.mp h) (y, Classical.choice ‹Nonempty Z›)


-- use OfLeftInverse?
private noncomputable def extrude_equiv [Nonempty Z] (F : Set (PortalMap X Y)) :
  F ≃ Set.range fun f : F ↦ extrude Z f.1 :=
    Equiv.ofInjective _ <| Subtype.restrict_injective (· ∈ F) <| extrude_injective Z


end extrude



abbrev ℱ (F : Set (PortalMap X Y)) := Set.range (fun f : F ↦ extrude I f.1)
variable {F : Set (PortalMap X Y)}

variable {S : Set (Y × I)}
variable (γ : GluingPattern S (Equiv.Perm (ℱ F)))
variable (Γ : GeneralizedMultiset (Equiv.Perm (ℱ F)) → Equiv.Perm (ℱ F))
variable [CombineTrans γ Γ] [TransportSymmetry (𝒢 γ Γ).closure_range]

#check MatSpace γ Γ



section slice_portal

variable (t : I)



abbrev Sₜ (S : Set (Y × I)) : Set Y := @Slice.incl' Y I t ⁻¹' S

noncomputable abbrev γₜ (γ : GluingPattern S (Equiv.Perm (ℱ F))) :
  GluingPattern (Sₜ t S) (Equiv.Perm F) where

  map a b := (extrude_equiv I F).permCongr.symm <|
    γ (Slice.sides_at_map_incl' a) (Slice.sides_at_map_incl' b)
  trans _ _ _ := Equiv.permCongr_symm _ ▸ Equiv.permCongr_mul _ _ _
    |>.symm.trans <| congr_arg _ <| γ.trans _ _ _

noncomputable abbrev Γₜ (Γ : GeneralizedMultiset (Equiv.Perm (ℱ F)) → Equiv.Perm (ℱ F)) :
  GeneralizedMultiset (Equiv.Perm F) → (Equiv.Perm F) :=
    fun 𝒰 ↦ (extrude_equiv I F).symm.permCongr <| Γ <| 𝒰.map
      (fun G ↦ ⟨G.index, fun i ↦ (extrude_equiv I F).permCongr (G.val i)⟩)
      (fun _ ⟨_, _⟩ ⟨h1, h2⟩ ↦ ⟨h1, funext fun i ↦
        congr_arg (extrude_equiv I F).permCongr (congr_fun h2 i)⟩)


noncomputable abbrev symmetricPermsₜ : Subgroup (Equiv.Perm F) :=
  (𝒢 γ Γ).closure_range.map (extrude_equiv I F).permCongrHom.symm



instance : CombineTrans (γₜ t γ) (Γₜ Γ) where
  trans {p} a b c := by

    have h := ‹CombineTrans γ Γ›.trans
      (Slice.sides_at_map_incl' (t := 0) a)
      (Slice.sides_at_map_incl' (t := 0) b)
      (Slice.sides_at_map_incl' (t := 0) c)

    unfold γₜ quattle recommendation_map GluingPattern.map at h ⊢
    unfold recommendation_gluing_pattern GluingPattern.map at h ⊢
    simp only at h ⊢

    --unfold HMul.hMul instHMul Mul.mul Equiv.Perm.instMul Equiv.trans
    --simp only
    --apply Equiv.ext
    --intro f
    --simp only [Equiv.Perm.coe_mul] at h ⊢
    unfold Γₜ

    unfold GeneralizedMultiset.of_function GenMulti.of_function at h ⊢
    simp only [Quotient.map_mk] at h ⊢
    rw [← Equiv.permCongr_mul]
    apply congr_arg


    simp only [Equiv.apply_symm_apply] at h ⊢




  --rw [← Equiv.permCongr_symm]



    #check Quotient.eq.mpr (by
      unfold GenMulti.instSetoid GenMulti.rel
      simp
      let e : relevant_portal_maps F p ≃ relevant_portal_maps (ℱ F) (p, 0) := by
        apply Equiv.subtypeEquiv (extrude_equiv I F)
        intro f
        unfold extrude_equiv Equiv.ofInjective Equiv.ofLeftInverse
        simp only [Equiv.coe_fn_mk]
        unfold extrude PortalMap.range
        simp only [Set.mem_range, Set.range_prodMap, Set.range_id, Set.mem_prod, Set.mem_univ,
          and_true]

      use e
      ext f f'
      congr



      simp

      unfold e Equiv.subtypeEquiv
      unfold extrude_equiv Equiv.ofInjective Equiv.ofLeftInverse extrude Prod.map
      simp?


      sorry : GenMulti.instSetoid (Equiv.Perm (ℱ F))
        { index := relevant_portal_maps F p,
            val := fun i ↦ (extrude_equiv I F).permCongr
              (recommendation_map (γₜ t γ) (f := i.1) _ _) }
        { index := relevant_portal_maps (ℱ F) (p, 0),
            val := fun i ↦ recommendation_map (f := i.1) γ _ _ })



    sorry


theorem map_slicePerms_eq : (𝒢 (γₜ t γ) (Γₜ Γ)).closure_range.map (extrude_equiv I F).permCongrHom =
  (𝒢 γ Γ).closure_range :=
    Subgroup.ext fun P ↦ by
    let hom := (extrude_equiv I F).permCongrHom
    --unfold symmetricPermsₜ
    apply Subgroup.mem_map.trans
    apply Iff.intro
    · exact fun ⟨P', hP', hP⟩ ↦
        -- hmm maybe better to not do it this way
        -- unfold γₜ and Γₜ instead
        Subgroup.mem_closure.mpr fun K hK ↦
        let ⟨x, hx, hxP'⟩ := Subgroup.mem_map.mp <| Subgroup.mem_closure.mp hP' (K.map hom.symm) (by
          intro _ _


          sorry)
        hP ▸ hxP' ▸ (hom.apply_symm_apply x).symm ▸ hx
    · exact fun hP ↦ ⟨hom.symm P, by

        sorry, by

        sorry⟩


theorem symmetricPerms_eq_slicePerms : symmetricPermsₜ γ Γ = (𝒢 (γₜ t γ) (Γₜ Γ)).closure_range :=
  Subgroup.map_symm_eq_iff_map_eq _ |>.mp (map_slicePerms_eq γ Γ t)



instance : TransportSymmetry (X := X) (Y := Y) (𝒢 (γₜ t γ) (Γₜ Γ)).closure_range where
  symmetry P f g q hf hg := by

    let ext_f := extrude_equiv I F
    let f' := ext_f f
    let g' := ext_f g
    let P' : (𝒢 γ Γ).closure_range := ⟨ext_f.permCongr P,
      (map_slicePerms_eq γ Γ t).symm ▸ Subgroup.mem_map_of_mem _ P.2⟩

    have h_prod_mem {l : F} (hl : q ∈ l.1.range) : (q, 0) ∈ (ext_f l).1.range :=
      ⟨(l.1.inv ⟨q, hl⟩, 0), (Prod.map_apply _ _ _ _).trans <|
        Prod.eq_iff_fst_eq_snd_eq.mpr ⟨l.1.inv_right ⟨q, hl⟩, rfl⟩⟩

    have h := ‹TransportSymmetry (𝒢 γ Γ).closure_range›.symmetry
      P' f' g' (q, 0) (h_prod_mem hf) (h_prod_mem hg)

    unfold transportOf at h ⊢
    unfold P' f' g' ext_f at h
    unfold extrude_equiv at h
    simp [Equiv.ofInjective_apply, Equiv.permCongr_apply,
      Equiv.ofInjective_symm_apply] at h
    unfold extrude Prod.map at h
    simp [Prod.mk.injEq] at h
    apply And.left at h

    have h_final {l : F} (hl : q ∈ l.1.range) :
      ((extrude I l.1).inv ⟨(q, 0), h_prod_mem hl⟩).1 = l.1.inv ⟨q, hl⟩ :=
        l.1.2.injective <| Eq.trans
          (by simpa only using congr_arg Prod.fst <| (ext_f l).1.inv_right _)
          (l.1.inv_right ⟨q, hl⟩).symm

    exact (h_final hf) ▸ (h_final hg) ▸ h







abbrev MatSpaceₜ : Type _ := MatSpace (γₜ t γ) (Γₜ Γ)






end slice_portal
















open Topology TopologicalSpace



def sideSlice (S : Set (X × I)) (t : I) : Set (Sides S) := {a | a.center.2 = t}

/-
omit [TopologicalSpace Y] in
@[simp] theorem snd_center_iff_sideSlice (t : I) (a : Sides S) :
  a ∈ sideSlice S t ↔ a.center.2 = t := Iff.rfl
-/

theorem map_mem_sideSlice {t : I} (x : Sides (Subtype.val ⁻¹' 𝒮 (ℱ F) S)) :
  (Sides.map (Y := Slice X t) IsEmbedding.subtypeVal x) ∈ sideSlice _ t :=
    congr_arg Prod.snd (x.map_comm _) |>.trans x.center.2


def to_sideSlice (F : Set (PortalMap X Y)) (S : Set (Y × I)) (t : I) :
  Sides (𝒮 F (Sₜ t S)) → sideSlice (𝒮 (ℱ F) S) t :=
    Set.codRestrict (Sides.map IsEmbedding.subtypeVal) _ map_mem_sideSlice


noncomputable def to_sideSlice_homeomorph {t : I}
  (h_bijective : Function.Bijective (to_sideSlice F S t)) :
    Sides (𝒮 F (Sₜ t S)) ≃ₜ sideSlice (𝒮 (ℱ F) S) t :=
  ⟨Equiv.ofBijective _ h_bijective,
    Continuous.codRestrict (Sides.continuous_map IsEmbedding.subtypeVal) map_mem_sideSlice,
  by

    -- use saturated sets?
    sorry⟩


noncomputable def from_sideSlice {t : I} (h_bijective : Function.Bijective (to_sideSlice F S t)) :
  sideSlice (𝒮 (ℱ F) S) t → Sides (𝒮 F (Sₜ t S)) :=
    Equiv.ofBijective (to_sideSlice F S t) h_bijective |>.symm


theorem rel_toSideSlice_iff (t : I) (a b) :
  matspace_rel (γₜ t γ) (Γₜ Γ) a b ↔
    matspace_rel γ Γ (to_sideSlice F S t a) (to_sideSlice F S t b) :=
      sorry

theorem rel_fromSideSlice_iff {t : I} (h_bijective : Function.Bijective (to_sideSlice F S t)) (a b) :
  matspace_rel γ Γ a.1 b.1 ↔
    matspace_rel (γₜ t γ) (Γₜ Γ) (from_sideSlice h_bijective a) (from_sideSlice h_bijective b) := by
  apply Iff.intro
  · exact fun h ↦ (rel_toSideSlice_iff γ Γ t _ _).mpr <|
      by simp [from_sideSlice, Equiv.ofBijective_apply_symm_apply]; exact h
  · intro h

    --exact rel_toSideSlice γ Γ t (from_sideSlice h_bijective a) (from_sideSlice h_bijective b) |>.mp h

    sorry

#check fun (t : I) ↦ Quotient.map (sa := matSpaceSetoid (γₜ t γ) (Γₜ Γ)) (sb := matSpaceSetoid γ Γ)
  (Sides.map (Y := Slice X t) IsEmbedding.subtypeVal) (rel_toSideSlice_iff γ Γ t · · |>.mp)


theorem hobbf (a b) (h_rel : matspace_rel γ Γ a b) : a.center.2 = b.center.2 := by
  apply h_rel.elim (congrArg (Prod.snd ∘ Sides.center) ·)
  intro ⟨ha, a', ha', hb⟩
  subst hb
  simp
  sorry




def matSlice (t : I) : Set (MatSpace γ Γ) := {m | m.lift (·.center.2) (hobbf γ Γ) = t}


theorem mem_sideSlice_of_mem_matSlice {t : I} {x : Sides (𝒮 (ℱ F) S)} (hx : ⟦x⟧ ∈ matSlice γ Γ t) :
  x ∈ sideSlice (𝒮 (ℱ F) S) t := hx


noncomputable def to_matSlice {t : I} (m : MatSpaceₜ γ Γ t) : matSlice γ Γ t :=
  ⟨m.map (sa := matSpaceSetoid (γₜ t γ) (Γₜ Γ)) (sb := matSpaceSetoid γ Γ)
    (Sides.map (Y := Slice X t) IsEmbedding.subtypeVal)
      (rel_toSideSlice_iff γ Γ t · · |>.mp),
    m.inductionOn map_mem_sideSlice⟩


noncomputable def from_matSlice {t : I} (h_bijective : Function.Bijective (to_sideSlice F S t))
  (m : matSlice γ Γ t) : MatSpaceₜ γ Γ t := Quotient.map
    (sa := matSpaceSetoid γ Γ |>.comap Subtype.val) (sb := matSpaceSetoid (γₜ t γ) (Γₜ Γ))
    (from_sideSlice h_bijective) (rel_fromSideSlice_iff γ Γ h_bijective · · |>.mp)
    (Setoid.comapQuotientEquiv _ _ |>.symm
      ⟨m, ⟨m.1.out, mem_sideSlice_of_mem_matSlice γ Γ <| m.1.out_eq.symm ▸ m.2⟩, m.1.out_eq⟩)



#check Homeomorph.isQuotientMap
#check IsQuotientMap.homeomorph

noncomputable def to_matSlice_homeomorph {t : I}
  (h_bijective : Function.Bijective (to_sideSlice F S t)) :
    MatSpaceₜ γ Γ t ≃ₜ matSlice γ Γ t where
  toFun := to_matSlice γ Γ
  invFun := from_matSlice γ Γ h_bijective

  left_inv := by
    intro m
    induction m using Quotient.inductionOn with | _ x => _

    simp only [to_matSlice, Quotient.map_mk]


    simp only [from_matSlice, Setoid.comapQuotientEquiv, Setoid.quotientKerEquivRange,
      Setoid.quotientKerEquivRangeKerLift, Equiv.ofInjective, Equiv.ofLeftInverse, Equiv.trans,
      Equiv.symm, DFunLike.coe, EquivLike.coe, Quotient.congrRight, Quot.congrRight, Quot.congr,
      Equiv.refl, Equiv.setCongr, Equiv.subtypeEquivProp, Equiv.subtypeEquiv, Function.comp,
      id_def, Setoid.kerLift, from_sideSlice, Equiv.ofBijective]



    sorry
  right_inv := sorry
  continuous_toFun := sorry
  continuous_invFun := sorry



















variable (hγ : (𝒢 γ Γ).isLocallyConsistent)
variable (realizer_basis : has_realizer_basis (𝒮 (ℱ F) S))
variable (sidesAt_inhabited : ∀ p, Inhabited (SidesAt (𝒮 (ℱ F) S) p))




def 𝒪 : Set (Set (X × I)) :=
  {U | ∃ (hU : IsOpen U) (p : X × I) (R : ComponentRealizer ⟨U, hU⟩ (𝒮 (ℱ F) S) p),
    (𝒢 γ Γ).respects_realizer R}


omit [TransportSymmetry (𝒢 γ Γ).closure_range] in
include hγ realizer_basis in theorem 𝒪_cover (p : X × I) : ∃ U ∈ 𝒪 γ Γ, p ∈ U :=
  let ⟨⟨U, isOpen_U⟩, R, hpU, _, hU⟩ :=
    (𝒢 γ Γ).has_respected_realizer_basis hγ realizer_basis (trivial : p ∈ ⊤)
  ⟨U, ⟨isOpen_U, p, R, hU⟩, hpU⟩



-- reformatting some functions from Chariot.lean to fit with what Rollercoaster expects

private noncomputable def chariot_transfer'
  {U : 𝒪 γ Γ} (p q : U.1) (C : Chariot (𝒢 γ Γ) p) :
    Chariot (𝒢 γ Γ) q :=
  C.transfer U.2.2.choose_spec.2 p.2 q.2

private def chariot_allSymmetric_transfer'
  {U : 𝒪 γ Γ} {p q : U.1} (C : Chariot (𝒢 γ Γ) p)
  (hC : C.allSymmetric) :
    (chariot_transfer' γ Γ sidesAt_inhabited p q C ).allSymmetric :=
  C.allSymmetric_transfer hC U.2.2.choose_spec.2 p.2 q.2



-- takes a sideAt p and a Rollercoaster to follow
open Classical in noncomputable def fiberTransport_a {t0 t1 : I} {p : X}
  (a : SidesAt (𝒮 (ℱ F) S) (p, t0)) (R : Rollercoaster (𝒪 γ Γ) (p, t0) (p, t1)) :
    MatSpace γ Γ :=

  let Ca0 : Chariot (𝒢 γ Γ) (p, t0) := ⟨(𝒢 γ Γ a ·), ((𝒢 γ Γ).trans a · ·)⟩
  let Ca1 : Chariot (𝒢 γ Γ) (p, t1) := R.jumpAll (chariot_transfer' γ Γ sidesAt_inhabited) Ca0

  have h0 : Ca0.allSymmetric := (Subgroup.mem_closure_of_mem ⟨(p, t0), a, ·, rfl⟩)
  have h1 : Ca1.allSymmetric := R.jumpAll_induction (chariot_transfer' γ Γ sidesAt_inhabited)
    h0 (chariot_allSymmetric_transfer' γ Γ sidesAt_inhabited)

  Ca1.toMatSpace h1



theorem fiberTransport_a_eq_of_coaster_eq {t0 t1 : I} {p : X}
  (a : SidesAt (𝒮 (ℱ F) S) (p, t0)) (R R' : Rollercoaster (𝒪 γ Γ) (p, t0) (p, t1))
  (h : Rollercoaster.rel (chariot_transfer' γ Γ sidesAt_inhabited) R R') :
    fiberTransport_a γ Γ sidesAt_inhabited a R = fiberTransport_a γ Γ sidesAt_inhabited a R' :=
  sorry--fun _ _ _ ↦ by rfl



-- this was written by Claude AI
noncomputable def segment (t0 t1 : I) : Path t0 t1 where
  toFun τ := Set.projIcc 0 1 zero_le_one ((1 - τ) * t0 + τ * t1)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

private noncomputable def fiber (p : X) (t0 t1 : I) : Path (p, t0) (p, t1) :=
  (Path.refl p).prod (segment t0 t1)

omit [TransportSymmetry (𝒢 γ Γ).closure_range] in
include hγ realizer_basis in private theorem exists_fiberCoaster (p : X) (t0 t1 : I) :
  ∃ R : Rollercoaster (𝒪 γ Γ) (p, t0) (p, t1), R.follows (fiber p t0 t1) :=
    Rollercoaster.exists_of_path (·.2.1) (𝒪_cover γ Γ hγ realizer_basis) (fiber p t0 t1)

private noncomputable def fiberCoaster (p : X) (t0 t1 : I) :
  Rollercoaster (𝒪 γ Γ) (p, t0) (p, t1) :=
    (exists_fiberCoaster γ Γ hγ realizer_basis p t0 t1).choose

omit [TransportSymmetry (𝒢 γ Γ).closure_range] in
private theorem fiberCoaster_follows (p : X) (t0 t1 : I) :
  fiberCoaster γ Γ hγ realizer_basis p t0 t1 |>.follows (fiber p t0 t1) :=
    (exists_fiberCoaster γ Γ hγ realizer_basis p t0 t1).choose_spec




-- Quotients out the choice of Rollercoaster
noncomputable def fiberTransport_b {p : X} {t0 : I}
  (a : SidesAt (𝒮 (ℱ F) S) (p, t0)) (t1 : I) :
    MatSpace γ Γ :=
  ⟦fiberCoaster γ Γ hγ realizer_basis p t0 t1⟧.lift
    (s := Rollercoaster.instSetoidRel <| chariot_transfer' γ Γ sidesAt_inhabited)
    (fiberTransport_a γ Γ sidesAt_inhabited a)
    (fiberTransport_a_eq_of_coaster_eq γ Γ sidesAt_inhabited a)



noncomputable def fiberTransport_c {t0 : I}
  (m : matSlice γ Γ t0) (t1 : I) :
    MatSpace γ Γ :=
  m.1.lift (s := matSpaceSetoid γ Γ)
    (fun x ↦ fiberTransport_b γ Γ hγ realizer_basis sidesAt_inhabited
      (p := x.center.1) (t0 := x.center.2) ⟨x, rfl⟩ t1)
    (by

      sorry)



theorem fiberTransport_mem_slice {t0 : I} (m : matSlice γ Γ t0) (t1 : I) :
  fiberTransport_c γ Γ hγ realizer_basis sidesAt_inhabited m t1 ∈ matSlice γ Γ t1 := by

  unfold matSlice --Quotient.out Quot.out
  simp?

  let p := m.1.out.center.1

  if h : (p, t1) ∈ 𝒰 (ℱ F) then
    /-rw [dif_pos h]
    rw [Sides.center_transport' _ _ (sidesAt_nonempty _ |>.some.2 ▸ h)]
    --rw [Sides.restrict_comm _ _]
    --rw [transport_eq_transportOf]
    --simp only
    --unfold transportOf


    -- we need transport to preserve the t=1. this is a property of our extruded F
    -/
    sorry
  else
    unfold fiberTransport_c fiberTransport_b fiberTransport_a
      Chariot.toMatSpace Chariot.toMatSpace_apply
    simp only
    exact sorry --dif_neg h ▸ congr_arg Prod.snd (sidesAt_nonempty (p, t1)).some.2





-- this one has the ending-time data and takes t0 explicitly
noncomputable def fiberTransport (t0 t1 : I) (m : matSlice γ Γ t0) : matSlice γ Γ t1 :=
  ⟨fiberTransport_c γ Γ hγ realizer_basis sidesAt_inhabited m t1,
    fiberTransport_mem_slice γ Γ hγ realizer_basis sidesAt_inhabited m t1⟩







theorem fiberTransport_trans (t0 t1 t2 : I) {m : matSlice γ Γ t0} :
  (fiberTransport γ Γ hγ realizer_basis sidesAt_inhabited t1 t2 <|
    fiberTransport γ Γ hγ realizer_basis sidesAt_inhabited t0 t1 m) =
  fiberTransport γ Γ hγ realizer_basis sidesAt_inhabited t0 t2 m := by





  --apply congr_fun
  unfold fiberTransport fiberTransport_c
  sorry


  /-intro ⟨m', hx⟩

  induction m' using Quotient.inductionOn with | _ x => _
  apply Subtype.eq
  apply Quotient.sound
  split
  · right
    -- use rel_of_homotopic with contraction of 0 --> 1 --> 0
    -- or use rel_of_follows-the-same-path to convert the return coaster into R.reverse
      -- and use "(R ++ R.reverse).jumpAll = id"
    sorry
  · left; sorry -- because theres only one side on that point-/


theorem fiberTransport_rfl {t : I} {m : matSlice γ Γ t} :
  fiberTransport γ Γ hγ realizer_basis sidesAt_inhabited t t m = m := by

  unfold fiberTransport fiberTransport_c fiberTransport_b
  apply Subtype.eq


  simp only [Quotient.lift_mk]
  let ⟨m', hx⟩ := m
  induction m' using Quotient.inductionOn with | _ x => _
  subst hx
  simp only [Quotient.lift_mk]

  let ⟨U, hU, hxU⟩ := 𝒪_cover γ Γ hγ realizer_basis x.center
  let link : Rollercoaster (𝒪 γ Γ) x.center x.center :=
    Rollercoaster.link (U := ⟨U, hU⟩) hxU hxU

  apply fiberTransport_a_eq_of_coaster_eq _ _ _ _ _ link (by
    -- they both follow (Path.refl x.center)
    sorry) |>.trans



  unfold fiberTransport_a Chariot.toMatSpace Chariot.toMatSpace_apply
  simp only
  split
  · apply Quotient.eq.mpr
    simp [Rollercoaster.jumpAll_link (chariot_transfer' γ Γ sidesAt_inhabited)
      (U := ⟨U, hU⟩) ⟨_, hxU⟩ ⟨_, hxU⟩]
    --unfold chariot_transfer' Chariot.transfer Chariot.transfer_apply

    right
    use Sides.center_transport'_mem _ _ _
    let y := sidesAt_inhabited x.center |>.default
    use y.1
    use by
      apply y.2.trans
      apply congr_arg Sides.center

      -- this is trivial. the types are just annoying -- nvm i substed it
      unfold Chariot.map chariot_transfer' Chariot.transfer Chariot.transfer_apply
      simp only [GluingPattern.refl_id, mul_one]


      --apply congr_arg Sides.center
      #check transport_one

      unfold Sides.transport' Sides.transport


      --simp only [Sides.center_transport']

      --simp [GluingPattern.refl_id]
      #check ComponentRealizer.sidesAtTransfer_eq_of_subset
      sorry
    sorry
  · apply Quotient.eq.mpr
    left; sorry --because theres only one side on that point



theorem fiberTransport_symm (t0 t1 : I) {m : matSlice γ Γ t0} :
  (fiberTransport γ Γ hγ realizer_basis sidesAt_inhabited t1 t0 <|
    fiberTransport γ Γ hγ realizer_basis sidesAt_inhabited t0 t1 m) = m :=
  (fiberTransport_trans _ _ _ _ _ _ _ _).trans (fiberTransport_rfl _ _ _ _ _)



theorem continuous_fiberTransport (t0 t1 : I) :
  Continuous (fiberTransport γ Γ hγ realizer_basis sidesAt_inhabited t0 t1) := by

  apply Continuous.subtype_mk
  apply Continuous.comp _ continuous_subtype_val
  apply Continuous.quotient_lift

  unfold fiberTransport_b

  --#check Quotient.eq.mpr (Rollercoaster.rel_of_homotopic )
  --apply continuous_of_continuousOn_iUnion_of_isOpen _ _ _
  sorry





private noncomputable def surface_independence_helper (t0 t1 : I) :
    matSlice γ Γ t0 ≃ₜ matSlice γ Γ t1 where
  toFun := fiberTransport γ Γ hγ realizer_basis sidesAt_inhabited t0 t1
  invFun := fiberTransport _ _ _ _ _ t1 t0
  left_inv _ := fiberTransport_symm _ _ _ _ _ t0 t1
  right_inv _ := fiberTransport_symm _ _ _ _ _ t1 t0
  continuous_toFun := continuous_fiberTransport _ _ _ _ _ t0 t1
  continuous_invFun := continuous_fiberTransport _ _ _ _ _ t1 t0


noncomputable def surface_independence
  (h0 : Function.Bijective (to_sideSlice F S 0))
  (h1 : Function.Bijective (to_sideSlice F S 1)) :
    MatSpaceₜ γ Γ 0 ≃ₜ MatSpaceₜ γ Γ 1 :=
  (to_matSlice_homeomorph γ Γ h0).trans <|
  (surface_independence_helper γ Γ hγ realizer_basis sidesAt_inhabited 0 1).trans
  (to_matSlice_homeomorph γ Γ h1).symm



#check surface_independence

end Portal
