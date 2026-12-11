--import Portals.CategoryTheory.EtaleSpace
--import Portals.Legacy.Basic

import Mathlib.CategoryTheory.Opposites
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
--import Mathlib.Order.Filter.Germ.Basic



-- Here's an outline of the things i need to write

--X Define the components presheaf
-- define sidespace of a TopCat morphism as etalespace of the sheafifcation
-- sidesspace as a functor Top ↓ Top → Top
-- projection into components
-- commutativity of stuff

--X portal maps can be its own short file with just the definition. Maybe unneccesary

-- for another file:
--X component realizing function φ
--X component realizers as discrete fibrations
-- portal maps preserve component realizers
-- do component realizers form a subcategory / subfunctor?
--X component transport function τ = φₚ⁻¹ ∘ φₐq

-- for later:
--X gluing pattern on an arbitrary group
--X transitivity
--X local consistency
-- the other local condition about unique representation
-- groupoid form
-- Material space as the orbit space of the groupoid

--X the union surface
--X the recommendation maps
--X commutativity of τ and π

-- the composition gluing pattern
-- transitivity
-- local consistency
-- etc

-- the equality gluing pattern
-- transitivity
-- local consistency
-- etc



open Topology TopologicalSpace CategoryTheory Opposite TopCat Limits

universe u
variable {X : Type u} [TopologicalSpace X]

namespace Portal

theorem connectedComponent_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    e '' connectedComponent x = connectedComponent (e x) := by
  sorry

-- okay, i need a theorem about how components match on homeomorphic spaces,
-- and also we can map functions across this equivalence
def ConnectedComponents.congr {Y : Type u} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y :=
  let f {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y'] (e' : X' ≃ₜ Y') :
      ConnectedComponents X' → ConnectedComponents Y' :=
    Quotient.map e' fun a b s ↦ (connectedComponent_homeomorph e' a).symm.trans <|
      (congr_arg (e' '' ·) s).trans (connectedComponent_homeomorph e' b)
  let f_prop {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y'] (e' : X' ≃ₜ Y') :
      ∀ (C : ConnectedComponents X'), f e'.symm (f e' C) = C := fun C ↦ by
    unfold f
    match C.exists_rep with
    | ⟨x, hx⟩ =>
    exact hx ▸ Quotient.map_mk e' _ x ▸ Quotient.map_mk e'.symm _ (e' x) ▸
      congr_arg (⟦·⟧) (e'.symm_apply_apply x)

  {
    toFun := f e
    invFun := f e.symm
    left_inv := f_prop e
    right_inv := e.symm_symm ▸ f_prop e.symm
  }





def punctured_components (S U : Set X) : Type u := ConnectedComponents (Subtype (U \ S))

def punctured_component_of_subset (S : Set X) {U V : Set X} (h : V ⊆ U) :
    punctured_components S V → punctured_components S U :=
      (continuous_subtype_val.subtype_mk fun ⟨_, hV, hS⟩ ↦ ⟨h hV, hS⟩).connectedComponentsMap


/- this is the one i want to use -/
def presheaf (S : Set X) : (Opens X)ᵒᵖ ⥤ (Type u)ᵒᵖ := ({
  obj := fun U ↦ punctured_components S U
  map := fun {V U} f ↦ punctured_component_of_subset S f.le
  map_id := by intro; ext ⟨_⟩; rfl
  map_comp := by intros; ext ⟨_⟩; rfl
} : Opens X ⥤ Type u).op


variable {FC : (Type u)ᵒᵖ → (Type u)ᵒᵖ → Type*} {CC : (Type u)ᵒᵖ → Type*}
variable [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
variable [ConcreteCategory (Type u)ᵒᵖ FC]

variable {FC' : (Type)ᵒᵖ → (Type)ᵒᵖ → Type*} {CC' : (Type)ᵒᵖ → Type*}
variable [∀ X Y, FunLike (FC' X Y) (CC' X) (CC' Y)]
variable [ConcreteCategory (Type)ᵒᵖ FC']

--#check fun S : Set X ↦ EtaleSpace (presheaf S)



-- for now im just writing in the behavior i need.
-- later this will use the co-etale space construction.
def Sides (S : Set X) : Type u := sorry --EtaleSpace (presheaf S)
instance instTopologicalSpaceSides (S : Set X) : TopologicalSpace (Sides S) := sorry



namespace Sides

variable {S : Set X}




def restrict_surface (S U : Set X) : Set U := (↑) ⁻¹' S



section center

def center : Sides S → X := sorry--(Sides S).proj

--theorem center_isLocalHomeomorph : IsLocalHomeomorph (center (S := S)) := sorry
theorem center_continuous : Continuous (center (S := S)) := sorry--(Sides S).proj_continuous

end center


def touchingComponent {S : Set X} : Sides S → punctured_components S Set.univ := sorry

--theorem touchingComponent_comm (S : Set X) {U V : Opens X} (h : V ≤ U) :
  --touchingComponent (S := restrict_surface S V) ∘ punctured_component_of_subset S h = lift ∘ touchingComponent := by sorry


section components

def restricted_punctured_components (S U : Set X) : Type u :=
  punctured_components (restrict_surface S U) Set.univ

def restrict_punctured_subtype {S U : Set X} :
    Subtype (U \ S) → Subtype (restrict_surface S U)ᶜ :=
  fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩

def lift_restricted_punctured_subtype {S U : Set X} :
    Subtype (restrict_surface S U)ᶜ → Subtype (U \ S) :=
  fun p ↦ ⟨p.1.1, p.1.2, p.2⟩

def restrict_punctured_component {S U : Set X} :
    punctured_components S U → restricted_punctured_components S U :=
  fun C ↦ by

  unfold punctured_components at C
  unfold restricted_punctured_components punctured_components
  rw [← Set.compl_eq_univ_diff]

  -- we should be able to abstract this more. were just transporting along a homeomorphism
  apply Quotient.map (sa := connectedComponentSetoid _)
    (restrict_punctured_subtype (S := S) (U := U))
  · intro ⟨a, haU, haS⟩ ⟨b, hbU, hbS⟩ hab
    unfold restrict_punctured_subtype
    unfold HasEquiv.Equiv instHasEquivOfSetoid connectedComponentSetoid at ⊢ hab
    simp? at ⊢ hab

    sorry
  exact C

def lift_restricted_punctured_component {S U : Set X} :
    restricted_punctured_components S U → punctured_components S U :=
  fun C ↦ by
  apply Quotient.map (sa := connectedComponentSetoid _)
    (lift_restricted_punctured_subtype (S := S) (U := U))
  · intro ⟨⟨a, haU⟩, haS⟩ ⟨⟨b, hbU⟩, hbS⟩ hab
    unfold lift_restricted_punctured_subtype
    unfold HasEquiv.Equiv instHasEquivOfSetoid connectedComponentSetoid at ⊢ hab
    simp? at ⊢ hab

    sorry
  exact Set.compl_eq_univ_diff (restrict_surface S U) ▸ C


/-
def punctured_components_restriction_equiv (S U : Set X) :
    Equiv (punctured_components S U) (restricted_punctured_components S U) :=
  {
    toFun := restrict_punctured_component S U
    invFun := lift_restricted_punctured_component S U
    left_inv := by sorry
    right_inv := by sorry
  }
-/


end components




section map
variable {Y : Type*} [TopologicalSpace Y] {f : Y → X}

def map (hf : IsEmbedding f) : Sides (f ⁻¹' S) → Sides S := sorry

@[simp] theorem map_comm (hf : IsEmbedding f) (σ : Sides (f ⁻¹' S)) :
  (σ.map hf).center = f σ.center := sorry

theorem isEmbedding_map (hf : IsEmbedding f) :
  @IsEmbedding (Sides (f ⁻¹' S)) (Sides S) _ _ (map hf) := sorry

theorem injective_map (hf : IsEmbedding f) :
  @Function.Injective _ (Sides S) (map hf) :=
    isEmbedding_map hf |>.injective

theorem continuous_map (hf : IsEmbedding f) :
  @Continuous (Sides (f ⁻¹' S)) (Sides S) _ _ (map hf) :=
    isEmbedding_map hf |>.continuous



theorem isOpenEmbedding_map (hf : IsOpenEmbedding f) :
  IsOpenEmbedding (map (S := S) hf.isEmbedding) := sorry

end map



-- we might be able to export this to the etale space file
open Classical in noncomputable def homeomorph_pullback_center
  {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : IsOpenEmbedding f) (S : Set Y) :
    Homeomorph (Sides (f ⁻¹' S)) { x : Sides S × X // x.1.center = f x.2 } := by
  have h : Set.univ ≃ₜ _ := (isOpenEmbedding_map (S := S) hf).homeomorphImage Set.univ
  rw [Set.image_univ] at h
  apply (Homeomorph.Set.univ (Sides (f ⁻¹' S))).symm.trans
  apply h.trans
  exact {
    toFun := fun ⟨a, ha⟩ ↦ ⟨⟨a, (choose ha).center⟩,
      (map_comm hf.isEmbedding _) ▸ congr_arg center (choose_spec ha).symm⟩
    invFun := fun ⟨⟨σ, p⟩, h⟩ ↦ by
      simp? at h
      use σ
      simp?
      -- i think this requires reasoning about sheaves
      sorry
    left_inv := sorry
    right_inv := sorry
    continuous_toFun := sorry
    continuous_invFun := sorry
  }



section lift
variable {U : Set X}

def lift : Sides (restrict_surface S U) → Sides (S) :=
  map IsEmbedding.subtypeVal

@[simp] theorem lift_comm (σ : Sides (restrict_surface S U)) : σ.lift.center = σ.center.1 :=
  σ.map_comm IsEmbedding.subtypeVal

theorem isOpenEmbedding_lift : IsOpen U → IsOpenEmbedding (lift (S := S) (U := U))
  | hU => isOpenEmbedding_map hU.isOpenEmbedding_subtypeVal

end lift








noncomputable def homeomorph_pullback_center_restrict (S : Set X) (U : Opens X) :
    Homeomorph (Sides (restrict_surface S U)) (center (S := S) ⁻¹' U) :=
  have h : IsOpenEmbedding Subtype.val := IsOpen.isOpenEmbedding_subtypeVal U.2
  (Subtype.range_coe_subtype ▸ SetLike.setOf_mem_eq U) ▸ Homeomorph.trans
    (homeomorph_pullback_center (S := restrict_surface S U) h)
    (pullbackHomeoPreimage center center_continuous Subtype.val h.isEmbedding)


theorem center_mem_of_restricted {U : Opens X} (σ : Sides (restrict_surface S U)) :
  σ.lift.center ∈ U :=
    σ.lift_comm ▸ σ.center.2


def restrict {U : Opens X} (σ : Sides S) (hσ : σ.center ∈ U := by assumption) :
  Sides (restrict_surface S U) :=
    sorry-- (homeomorph_pullback_center_restrict S U).symm ⟨σ, hσ⟩


theorem restrict_injective {U : Opens X} : Function.Injective
  fun (σ : {x : Sides S // x.center ∈ U}) ↦ σ.1.restrict σ.2 :=
    sorry --fun _ _ h ↦ Homeomorph.injective _ h


@[simp] theorem lift_restrict {U : Opens X} (σ : Sides S) (hσ : σ.center ∈ U := by assumption) :
    σ.restrict.lift = σ := by
  sorry

@[simp] theorem restrict_lift {U : Opens X} (σ : Sides (restrict_surface S U)) :
  σ.lift.restrict σ.center_mem_of_restricted = σ :=
    isOpenEmbedding_lift U.2 |>.injective (σ.lift.lift_restrict σ.center_mem_of_restricted)


@[simp] theorem restrict_comm {U : Opens X} (σ : Sides S) (hσ : σ.center ∈ U := by assumption) :
  σ.restrict.center = ⟨σ.center, hσ⟩ :=
    Subtype.val_injective (σ.lift_restrict ▸ σ.restrict.lift_comm |>.symm)


def subsurface_colift {T : Set X} : S ⊆ T → Sides T → Sides S := sorry

-- if we can relax the isOpenEmbedding condition on Sides.map then we can use map_comm to prove this
theorem subsurface_colift_comm {T : Set X} (h : S ⊆ T) (σ : Sides T) :
  σ.center = (subsurface_colift h σ).center := sorry




end Sides



end Portal




/-

noncomputable def precosheaf2 {X S : TopCat} (i : S ⟶ X) : Over X ⥤ Type := {
  obj := fun f ↦ ConnectedComponents ↑(pullback i f.hom)
  map := fun {g f} t ↦
    let t' := pullback.map i g.hom i f.hom (𝟙 _) t.left (𝟙 _) rfl (by cat_disch)
    Quot.map t' (fun a b hab ↦
      connectedComponent_eq ((hab ▸ Continuous.image_connectedComponent_subset
      (ConcreteCategory.hom t').continuous a) ⟨b, mem_connectedComponent, rfl⟩))
  map_id := by intro; ext ⟨_⟩; cat_disch
  map_comp := by
    intros
    ext ⟨_⟩
    simp only [Functor.id_obj, Over.comp_left, types_comp_apply, Quot.map]
    rw [← ConcreteCategory.comp_apply]
    rw [pullback.map_comp]
    rfl
}



/- a working version that doesnt account for S -/
def precosheaf3 {X : TopCat} : Over X ⥤ Type := {
  obj := fun U ↦ ConnectedComponents U.left
  map := fun {V U} f ↦ Quot.map f.left (fun a b hab ↦
    connectedComponent_eq ((hab ▸ Continuous.image_connectedComponent_subset
    (ConcreteCategory.hom f.left).continuous a) ⟨b, mem_connectedComponent, rfl⟩))
  map_id := by intro; ext ⟨_⟩; rfl
  map_comp := by intros; ext ⟨_⟩; rfl
}


-/
