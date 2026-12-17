import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.noetherian_affine_morphisms
import Background.scheme_tower_projection
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def noetherian_preservation_prop : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), normalized_blowup π Z → AlgebraicGeometry.IsNoetherian X'

structure blowup_stage_data {S : Scheme.{u}} (s : scheme_tower S) (n : ℕ) : Type (u + 1) where
  ratio_preimage_under_embedding : Scheme.{u}
  emb : s.obj n ⟶ ratio_preimage_under_embedding
  emb_is_closed_immersion : AlgebraicGeometry.IsClosedImmersion emb
  is_noetherian_ratio : n ≤ s.length → AlgebraicGeometry.IsNoetherian ratio_preimage_under_embedding

private theorem iso_zero_comp_closed_immersion {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (s : scheme_tower S) :
    AlgebraicGeometry.IsClosedImmersion (s.isoZero.hom ≫ ι) := by
  have : AlgebraicGeometry.IsClosedImmersion s.isoZero.hom := inferInstance
  infer_instance

private theorem blowup_is_noetherian (hno : noetherian_preservation_prop.{u})
    {A : Scheme.{u}} (hA : AlgebraicGeometry.IsNoetherian A) (Z : A.IdealSheafData) :
    AlgebraicGeometry.IsNoetherian (ideal_sheaf_blowup Z) := by
  have := hA
  exact hno A (ideal_sheaf_blowup Z) (ideal_sheaf_blowup.proj Z) Z (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property Z)

private theorem comap_ker_closed_immersion_id {S' A : Scheme.{u}} (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) :
    (pushforward_ideal σ J).comap σ = J := by
  have h : pushforward_ideal σ J = J.map σ := rfl
  rw [h]
  exact ideal_sheaf_data_map_comap_eq σ J

private theorem comap_support_subset_ideal_sheaf_smooth_resolution_3 {S' A : Scheme.{u}} (σ : S' ⟶ A) (Z : A.IdealSheafData) :
    σ.base ⁻¹' (Z.support : Set ↥A) ⊆ ((Z.comap σ).support : Set ↥S') := by
  simp [Scheme.IdealSheafData.support_comap]

private theorem lift_to_blowup (hres : existence_of_factorization_through_closed_immersion.{u})
    {S' A : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian A] (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) {S'' : Scheme.{u}}
    (f : S'' ⟶ S') (hf : normalized_blowup f J)
    (hc : ∀ T ∈ irreducibleComponents ↥S', ¬ T ⊆ (J.support : Set ↥S')) :
    ∃ τ : S'' ⟶ ideal_sheaf_blowup (pushforward_ideal σ J),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ ideal_sheaf_blowup.proj (pushforward_ideal σ J) = f ≫ σ ∧
      τ.ker = ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj (pushforward_ideal σ J)) (pushforward_ideal σ J) σ.ker := by
  have hπ : normalized_blowup (ideal_sheaf_blowup.proj (pushforward_ideal σ J)) (pushforward_ideal σ J) :=
    ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property _
  have hcomap : (pushforward_ideal σ J).comap σ = J := comap_ker_closed_immersion_id σ J
  have hsupp : ∀ T ∈ irreducibleComponents ↥S',
      ¬ (σ.base '' T) ⊆ ((pushforward_ideal σ J).support : Set ↥A) := by
    intro T hT hsub
    refine hc T hT ?_
    have h2 := (Set.image_subset_iff.mp hsub).trans (comap_support_subset_ideal_sheaf_smooth_resolution_3 σ (pushforward_ideal σ J))
    rwa [hcomap] at h2
  obtain ⟨ψ, h_cont_diff_local_inverse, h_cont_diff_at⟩ := hres A (ideal_sheaf_blowup (pushforward_ideal σ J)) S' σ
    (ideal_sheaf_blowup.proj (pushforward_ideal σ J)) (pushforward_ideal σ J) hπ hsupp
  rw [hcomap] at h_cont_diff_at
  have hab : h_cont_diff_at.lift f hf.1 ≫ ψ = f := h_cont_diff_at.lift_factors_through_pi f hf.1
  have hba : hf.lift ψ h_cont_diff_at.1 ≫ f = ψ := hf.lift_factors_through_pi ψ h_cont_diff_at.1
  have index_le_length : h_cont_diff_at.lift f hf.1 ≫ hf.lift ψ h_cont_diff_at.1 = 𝟙 S'' := by
    refine hf.lift_injective_chain_submodule_lifts hf.1 ?_ (Category.id_comp f)
    rw [Category.assoc, hba, hab]
  have h_lift_comp : hf.lift ψ h_cont_diff_at.1 ≫ h_cont_diff_at.lift f hf.1 = 𝟙 _ := by
    refine h_cont_diff_at.lift_injective_chain_submodule_lifts h_cont_diff_at.1 ?_ (Category.id_comp ψ)
    rw [Category.assoc, hab, hba]
  have : IsIso (h_cont_diff_at.lift f hf.1) := ⟨⟨hf.lift ψ h_cont_diff_at.1, index_le_length, h_lift_comp⟩⟩
  refine ⟨h_cont_diff_at.lift f hf.1 ≫
      (ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj (pushforward_ideal σ J)) (pushforward_ideal σ J) σ.ker).subschemeι,
    inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← h_cont_diff_local_inverse, ← Category.assoc, hab]
  · rw [Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_subschemeι _

private theorem lift_to_blowup_stage (hres : existence_of_factorization_through_closed_immersion.{u})
    (h_noetherian_4 : noetherian_preservation_prop.{u}) {S : Scheme.{u}} (s : scheme_tower S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    ∃ τ : s.obj (n + 1) ⟶ ideal_sheaf_blowup (pushforward_ideal σ (s.center n)),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ ideal_sheaf_blowup.proj (pushforward_ideal σ (s.center n)) = s.map n ≫ σ ∧
      τ.ker = ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj (pushforward_ideal σ (s.center n)))
          (pushforward_ideal σ (s.center n)) σ.ker := by
  have := hσ
  have := hA
  have : AlgebraicGeometry.IsLocallyNoetherian A := inferInstance
  exact lift_to_blowup hres σ (s.center n) (s.map n) (s.blowup_map n hn) hc

private def lift_to_blowup_stage_choice (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) {S : Scheme.{u}} (s : scheme_tower S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    s.obj (n + 1) ⟶ ideal_sheaf_blowup (pushforward_ideal σ (s.center n)) :=
  (lift_to_blowup_stage hres hno s n hn A σ hσ hA hc).choose

private theorem lift_to_blowup_stage_is_closed_immersion (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) {S : Scheme.{u}} (s : scheme_tower S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    AlgebraicGeometry.IsClosedImmersion (lift_to_blowup_stage_choice hres hno s n hn A σ hσ hA hc) :=
  (lift_to_blowup_stage hres hno s n hn A σ hσ hA hc).choose_spec.1

private theorem lift_to_blowup_stage_commutes (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) {S : Scheme.{u}} (s : scheme_tower S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    lift_to_blowup_stage_choice hres hno s n hn A σ hσ hA hc ≫ ideal_sheaf_blowup.proj (pushforward_ideal σ (s.center n)) =
      s.map n ≫ σ :=
  (lift_to_blowup_stage hres hno s n hn A σ hσ hA hc).choose_spec.2.1

private theorem lift_to_blowup_stage_kernel (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) {S : Scheme.{u}} (s : scheme_tower S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    (lift_to_blowup_stage_choice hres hno s n hn A σ hσ hA hc).ker =
      ideal_sheaf_data_ker_of_morphism (ideal_sheaf_blowup.proj (pushforward_ideal σ (s.center n)))
        (pushforward_ideal σ (s.center n)) σ.ker :=
  (lift_to_blowup_stage hres hno s n hn A σ hσ hA hc).choose_spec.2.2

private def initial_blowup_stage {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) : blowup_stage_data s 0 where
  ratio_preimage_under_embedding := X
  emb := s.isoZero.hom ≫ ι
  emb_is_closed_immersion := iso_zero_comp_closed_immersion ι s
  is_noetherian_ratio := fun _ => inferInstance

private def next_blowup_stage (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) {S : Scheme.{u}} (s : scheme_tower S)
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : blowup_stage_data s n) :
    Σ t : blowup_stage_data s (n + 1), (t.ratio_preimage_under_embedding ⟶ st.ratio_preimage_under_embedding) :=
  if h : n < s.length then
    ⟨{ ratio_preimage_under_embedding := ideal_sheaf_blowup (pushforward_ideal st.emb (s.center n))
       emb := lift_to_blowup_stage_choice hres hno s n h st.ratio_preimage_under_embedding st.emb st.emb_is_closed_immersion
         (st.is_noetherian_ratio (Nat.le_of_lt h)) (center_eq_comap_3 n h)
       emb_is_closed_immersion := lift_to_blowup_stage_is_closed_immersion hres hno s n h st.ratio_preimage_under_embedding st.emb
         st.emb_is_closed_immersion (st.is_noetherian_ratio (Nat.le_of_lt h)) (center_eq_comap_3 n h)
       is_noetherian_ratio := fun _ =>
         blowup_is_noetherian hno (st.is_noetherian_ratio (Nat.le_of_lt h))
           (pushforward_ideal st.emb (s.center n)) },
     ideal_sheaf_blowup.proj (pushforward_ideal st.emb (s.center n))⟩
  else
    ⟨{ ratio_preimage_under_embedding := s.obj (n + 1)
       emb := 𝟙 (s.obj (n + 1))
       emb_is_closed_immersion := inferInstance
       is_noetherian_ratio := fun hle => absurd (Nat.lt_of_succ_le hle) h },
     s.map n ≫ st.emb⟩

private theorem next_stage_morphism_satisfies_predicate (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) {S : Scheme.{u}} (s : scheme_tower S)
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : blowup_stage_data s n) (h : n < s.length) :
    normalized_blowup (next_blowup_stage hres hno s center_eq_comap_3 n st).2 (pushforward_ideal st.emb (s.center n)) := by
  unfold next_blowup_stage
  rw [dif_pos h]
  exact ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property _

private theorem next_stage_commutes (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) {S : Scheme.{u}} (s : scheme_tower S)
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : blowup_stage_data s n) :
    (next_blowup_stage hres hno s center_eq_comap_3 n st).1.emb ≫ (next_blowup_stage hres hno s center_eq_comap_3 n st).2 =
      s.map n ≫ st.emb := by
  unfold next_blowup_stage
  by_cases h : n < s.length
  · rw [dif_pos h]
    exact lift_to_blowup_stage_commutes hres hno s n h st.ratio_preimage_under_embedding st.emb st.emb_is_closed_immersion
      (st.is_noetherian_ratio (Nat.le_of_lt h)) (center_eq_comap_3 n h)
  · rw [dif_neg h]
    exact Category.id_comp _

private theorem kernel_of_step_embedding (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) {S : Scheme.{u}} (s : scheme_tower S)
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : blowup_stage_data s n) (h : n < s.length) :
    (next_blowup_stage hres hno s center_eq_comap_3 n st).1.emb.ker =
      ideal_sheaf_data_ker_of_morphism (next_blowup_stage hres hno s center_eq_comap_3 n st).2
        (pushforward_ideal st.emb (s.center n)) st.emb.ker := by
  unfold next_blowup_stage
  rw [dif_pos h]
  exact lift_to_blowup_stage_kernel hres hno s n h st.ratio_preimage_under_embedding st.emb st.emb_is_closed_immersion
    (st.is_noetherian_ratio (Nat.le_of_lt h)) (center_eq_comap_3 n h)

private def inductive_filtration_step {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    ∀ n : ℕ, blowup_stage_data s n := fun n =>
  Nat.rec (motive := fun n => blowup_stage_data s n) (initial_blowup_stage ι s)
    (fun m st => (next_blowup_stage hres hno s center_eq_comap_3 m st).1) n

private def filtration_step_morphism {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (inductive_filtration_step ι s hres hno center_eq_comap_3 (n + 1)).ratio_preimage_under_embedding ⟶ (inductive_filtration_step ι s hres hno center_eq_comap_3 n).ratio_preimage_under_embedding :=
  (next_blowup_stage hres hno s center_eq_comap_3 n (inductive_filtration_step ι s hres hno center_eq_comap_3 n)).2

private theorem center_avoids_irreducible_components {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    normalized_blowup (filtration_step_morphism ι s hres hno center_eq_comap_3 n)
      (pushforward_ideal (inductive_filtration_step ι s hres hno center_eq_comap_3 n).emb (s.center n)) :=
  next_stage_morphism_satisfies_predicate hres hno s center_eq_comap_3 n (inductive_filtration_step ι s hres hno center_eq_comap_3 n) hn

def lifted_filtration_ideal_sheaf_smooth_resolution {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) : scheme_tower X where
  length := s.length
  obj := fun n => (inductive_filtration_step ι s hres hno center_eq_comap_3 n).ratio_preimage_under_embedding
  map := fun n => filtration_step_morphism ι s hres hno center_eq_comap_3 n
  isoZero := Iso.refl X
  center := fun n => pushforward_ideal (inductive_filtration_step ι s hres hno center_eq_comap_3 n).emb (s.center n)
  blowup_map := fun n hn => center_avoids_irreducible_components ι s hres hno center_eq_comap_3 n hn

def lifted_filtration_embedding {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    s.obj n ⟶ (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).obj n :=
  (inductive_filtration_step ι s hres hno center_eq_comap_3 n).emb

@[simp]
theorem lifted_filtration_length_eq {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).length = s.length := rfl

theorem lifted_filtration_zero_is_X {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).obj 0 = X := rfl

theorem lifted_filtration_iso_zero_refl {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).isoZero = Iso.refl X := rfl

@[simp]
theorem lifted_filtration_center_formula {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).center n =
      pushforward_ideal (lifted_filtration_embedding ι s hres hno center_eq_comap_3 n) (s.center n) := rfl

theorem lifted_filtration_noetherian {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).obj n) :=
  (inductive_filtration_step ι s hres hno center_eq_comap_3 n).is_noetherian_ratio hn

theorem lifted_filtration_embedding_closed {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (lifted_filtration_embedding ι s hres hno center_eq_comap_3 n) :=
  (inductive_filtration_step ι s hres hno center_eq_comap_3 n).emb_is_closed_immersion

theorem lifted_filtration_zero_morphism {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    lifted_filtration_embedding ι s hres hno center_eq_comap_3 0 = s.isoZero.hom ≫ ι := rfl

theorem lifted_filtration_commutes {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    lifted_filtration_embedding ι s hres hno center_eq_comap_3 (n + 1) ≫ (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).map n =
      s.map n ≫ lifted_filtration_embedding ι s hres hno center_eq_comap_3 n :=
  next_stage_commutes hres hno s center_eq_comap_3 n (inductive_filtration_step ι s hres hno center_eq_comap_3 n)

theorem lifted_filtration_kernel_formula {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    (lifted_filtration_embedding ι s hres hno center_eq_comap_3 (n + 1)).ker =
      ideal_sheaf_data_ker_of_morphism ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).map n)
        ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).center n)
        (lifted_filtration_embedding ι s hres hno center_eq_comap_3 n).ker :=
  kernel_of_step_embedding hres hno s center_eq_comap_3 n (inductive_filtration_step ι s hres hno center_eq_comap_3 n) hn

theorem lifted_filtration_preserves_property {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    filtration_descends_along_closed_immersion ι s.to_sphereLike (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).to_sphereLike := by
  refine ⟨rfl, ⟨fun i _ => lifted_filtration_embedding ι s hres hno center_eq_comap_3 i,
    fun i _ => lifted_filtration_embedding_closed ι s hres hno center_eq_comap_3 i, ?_, ?_, ?_, ?_⟩⟩
  · show (s.isoZero.hom ≫ ι) ≫ 𝟙 X = s.isoZero.hom ≫ ι
    exact Category.comp_id _
  · intro i hi
    show lifted_filtration_embedding ι s hres hno center_eq_comap_3 (i + 1) ≫
        (lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).to_sphereLike.blowup_sequence_step i =
      s.to_sphereLike.blowup_sequence_step i ≫ lifted_filtration_embedding ι s hres hno center_eq_comap_3 i
    rw [scheme_tower.to_sphereLike_map, scheme_tower.to_sphereLike_map]
    exact lifted_filtration_commutes ι s hres hno center_eq_comap_3 i
  · intro i _
    rfl
  · intro i hi
    show (lifted_filtration_embedding ι s hres hno center_eq_comap_3 (i + 1)).ker =
      ideal_sheaf_data_ker_of_morphism ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).to_sphereLike.blowup_sequence_step i)
        ((lifted_filtration_ideal_sheaf_smooth_resolution ι s hres hno center_eq_comap_3).to_sphereLike.center i)
        (lifted_filtration_embedding ι s hres hno center_eq_comap_3 i).ker
    rw [scheme_tower.to_sphereLike_map]
    exact lifted_filtration_kernel_formula ι s hres hno center_eq_comap_3 i hi

end ideal_sheaf_smooth_resolution
