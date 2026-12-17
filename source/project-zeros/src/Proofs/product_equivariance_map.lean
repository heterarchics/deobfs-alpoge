module

public import Proofs.sieve_weighted_measure
import Proofs.uniform_random_var_equiv
import Proofs.kernel_equivariance_local
import Proofs.probabilistic_independence_bounds_4
import Proofs.finset_sum_pair_ops
import Proofs.independent_family_props
import Proofs.step_function_integration
import Proofs.joint_measure_shifts
import Proofs.distance_correction_invariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve)

structure approximation_data_field_sieve_construction (Γ : Type) [Fintype Γ] where
  Y : (product_finite_type → Γ) → w.A.M.F
  eqv : Eqv Y
  mean : ∀ X, uniform_random_variable X → (Y X).step_mean = 0
  fix : ∀ X, uniform_random_variable X → stabilizer_of_coloring X (Y X)

namespace approximation_data_field_sieve_construction

variable {w}

section Aux

theorem projection_is_measurable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (α : σ) : uniform_fiber_cardinality (fun a : (∀ β, Γ β) => a α) := by
  intro c
  have e1 : {a : ∀ β, Γ β // a α = c} ≃ {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} :=
    (Equiv.piSplitAt α Γ).subtypeEquiv fun a => Iff.rfl
  have e2 : {q : Γ α × (∀ β : {β // β ≠ α}, Γ β) // q.1 = c} ≃
      {x : Γ α // x = c} × (∀ β : {β // β ≠ α}, Γ β) :=
    Equiv.prodSubtypeFstEquivSubtypeProd (p := fun x : Γ α => x = c)
  rw [Nat.card_congr (e1.trans e2), Nat.card_prod, Nat.card_unique, one_mul, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.piSplitAt α Γ), Fintype.card_prod, mul_comm]

theorem indep_fst {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : product_finite_type → Γ × Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    uniform_random_variable fun o => (Z o).1 :=
  uniform_random_variable.fst_2 (E := fun o => (Z o).1) (E' := fun o => (Z o).2) one_point_weighted_sum_probabilistic_independence_bounds

theorem pair_independent_snd {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : product_finite_type → Γ × Δ} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    uniform_random_variable fun o => (Z o).2 :=
  uniform_random_variable.snd (E := fun o => (Z o).1) (E' := fun o => (Z o).2) one_point_weighted_sum_probabilistic_independence_bounds

theorem add_preserves_property_product_equivariance {Δ : Type} {Z : product_finite_type → Δ} {x y : w.A.M.F} (hx : stabilizer_of_coloring Z x) (hy : stabilizer_of_coloring Z y) :
    stabilizer_of_coloring Z (x ⊞₂ y) := by
  intro g hg
  rw [smul_add_distributive, hx g hg, hy g hg]

theorem smear_preserves_property {Δ : Type} {Z : product_finite_type → Δ} {x : w.A.M.F} (hx : stabilizer_of_coloring Z x) (c : ℝ≥0) : stabilizer_of_coloring Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem finset_sum_preserves_property_product_equivariance {Δ τ : Type} {Z : product_finite_type → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, stabilizer_of_coloring Z (u i)) : stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  intro g hg
  rw [smul_finite_sum]
  exact finset_sum_congr_modular_pair_constructions fun i hi => hu i hi g hg

end Aux

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]

def max_of_equivariance_maps (F : ∀ α, approximation_data_field_sieve_construction w (Γ α)) (X : product_finite_type → ∀ α, Γ α) : w.A.M.F :=
  span_of_finset_pairwise Finset.univ fun α => (F α).Y fun o => X o α

theorem equiv_of_family (F : ∀ α, approximation_data_field_sieve_construction w (Γ α)) : Eqv (max_of_equivariance_maps F) := by
  intro g X hX
  simp only [max_of_equivariance_maps]
  rw [smul_finite_sum]
  exact finset_sum_congr_modular_pair_constructions fun α _ => (F α).eqv g _ (hX.comp (projection_is_measurable α))

theorem mean_zero_of_family (F : ∀ α, approximation_data_field_sieve_construction w (Γ α)) (X : product_finite_type → ∀ α, Γ α) (hX : uniform_random_variable X) : (max_of_equivariance_maps F X).step_mean = 0 := by
  simp only [max_of_equivariance_maps]
  rw [additive_combinatorics_sieve.sum_zero_mean]
  exact Finset.sum_eq_zero fun α _ => (F α).mean _ (hX.comp (projection_is_measurable α))

theorem fix_of_family (F : ∀ α, approximation_data_field_sieve_construction w (Γ α)) (X : product_finite_type → ∀ α, Γ α) (hX : uniform_random_variable X) : stabilizer_of_coloring X (max_of_equivariance_maps F X) := by
  simp only [max_of_equivariance_maps]
  exact finset_sum_preserves_property_product_equivariance _ fun α _ =>
    ((F α).fix _ (hX.comp (projection_is_measurable α))).mono fun ω ω' h => congrFun h α

def iInf_mem_x (F : ∀ α, approximation_data_field_sieve_construction w (Γ α)) : approximation_data_field_sieve_construction w (∀ α, Γ α) where
  Y := max_of_equivariance_maps F
  eqv := equiv_of_family F
  mean := mean_zero_of_family F
  fix := fix_of_family F

end Pi

section Box

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def pair_apply_x (ξ : approximation_data_field_sieve_construction w Γ) (y : approximation_data_field_sieve_construction w Δ) (Z : product_finite_type → Γ × Δ) : w.A.M.F :=
  ξ.Y (fun o => (Z o).1) ⊞₂ y.Y (fun o => (Z o).2)

theorem equiv_of_pair (ξ : approximation_data_field_sieve_construction w Γ) (y : approximation_data_field_sieve_construction w Δ) : Eqv (pair_apply_x ξ y) := by
  intro g Z one_point_weighted_sum_probabilistic_independence_bounds
  simp only [pair_apply_x]
  rw [smul_add_distributive, ξ.eqv g _ (indep_fst one_point_weighted_sum_probabilistic_independence_bounds), y.eqv g _ (pair_independent_snd one_point_weighted_sum_probabilistic_independence_bounds)]
  rfl

theorem mean_zero_of_pair (ξ : approximation_data_field_sieve_construction w Γ) (y : approximation_data_field_sieve_construction w Δ) (Z : product_finite_type → Γ × Δ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) :
    (pair_apply_x ξ y Z).step_mean = 0 := by
  simp only [pair_apply_x]
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ξ.mean _ (indep_fst one_point_weighted_sum_probabilistic_independence_bounds), y.mean _ (pair_independent_snd one_point_weighted_sum_probabilistic_independence_bounds), add_zero]

theorem fix_of_pair (ξ : approximation_data_field_sieve_construction w Γ) (y : approximation_data_field_sieve_construction w Δ) (Z : product_finite_type → Γ × Δ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) : stabilizer_of_coloring Z (pair_apply_x ξ y Z) := by
  simp only [pair_apply_x]
  exact add_preserves_property_product_equivariance ((ξ.fix _ (indep_fst one_point_weighted_sum_probabilistic_independence_bounds)).mono fun ω ω' h => congrArg Prod.fst h)
    ((y.fix _ (pair_independent_snd one_point_weighted_sum_probabilistic_independence_bounds)).mono fun ω ω' h => congrArg Prod.snd h)

def box (ξ : approximation_data_field_sieve_construction w Γ) (y : approximation_data_field_sieve_construction w Δ) : approximation_data_field_sieve_construction w (Γ × Δ) where
  Y := pair_apply_x ξ y
  eqv := equiv_of_pair ξ y
  mean := mean_zero_of_pair ξ y
  fix := fix_of_pair ξ y

end Box

section h_section_9

variable {Γ : Type} [Fintype Γ]

theorem equiv_smul_product_equivariance (c : ℝ≥0) (ξ : approximation_data_field_sieve_construction w Γ) : Eqv fun X => c • ξ.Y X := by
  intro g X hX
  rw [smul_comm, ξ.eqv g X hX]

theorem mean_zero_smul (c : ℝ≥0) (ξ : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) : (c • ξ.Y X).step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, ξ.mean X hX, mul_zero]

theorem fix_smul (c : ℝ≥0) (ξ : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) : stabilizer_of_coloring X (c • ξ.Y X) := by
  exact smear_preserves_property (ξ.fix X hX) c

def smul (c : ℝ≥0) (ξ : approximation_data_field_sieve_construction w Γ) : approximation_data_field_sieve_construction w Γ where
  Y X := c • ξ.Y X
  eqv := equiv_smul_product_equivariance c ξ
  mean := mean_zero_smul c ξ
  fix := fix_smul c ξ

theorem equiv_smul_tower (c : ℝ≥0) : Eqv fun X : product_finite_type → Γ => c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X := by
  intro g X hX
  rw [smul_comm, W_equivariance g hX.1]

theorem mean_zero_smul_tower (c : ℝ≥0) (X : product_finite_type → Γ) (hX : uniform_random_variable X) : (c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X).step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (loc_implies_of_construction hX.1).step_mean, mul_zero]

theorem fix_smul_tower (c : ℝ≥0) (X : product_finite_type → Γ) (hX : uniform_random_variable X) : stabilizer_of_coloring X (c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X) := by
  exact smear_preserves_property (W_Z_satisfies_predicate hX.1) c

def scaled_cycle (c : ℝ≥0) : approximation_data_field_sieve_construction w Γ where
  Y X := c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant X
  eqv := equiv_smul_tower c
  mean := mean_zero_smul_tower c
  fix := fix_smul_tower c

end h_section_9

section Comap

variable {Γ Γ' : Type} [Fintype Γ] [Fintype Γ']

theorem pullback_eqv (ξ : approximation_data_field_sieve_construction w Γ) (f : Γ' → Γ) (hf : ∀ X : product_finite_type → Γ', uniform_random_variable X → uniform_random_variable fun o => f (X o)) :
    Eqv fun X : product_finite_type → Γ' => ξ.Y fun o => f (X o) := by
  intro g X hX
  exact ξ.eqv g _ (hf X hX)

theorem pullback_mean_zero (ξ : approximation_data_field_sieve_construction w Γ) (f : Γ' → Γ) (hf : ∀ X : product_finite_type → Γ', uniform_random_variable X → uniform_random_variable fun o => f (X o))
    (X : product_finite_type → Γ') (hX : uniform_random_variable X) : (ξ.Y fun o => f (X o)).step_mean = 0 :=
  ξ.mean _ (hf X hX)

theorem pullback_fix (ξ : approximation_data_field_sieve_construction w Γ) (f : Γ' → Γ) (hf : ∀ X : product_finite_type → Γ', uniform_random_variable X → uniform_random_variable fun o => f (X o))
    (X : product_finite_type → Γ') (hX : uniform_random_variable X) : stabilizer_of_coloring X (ξ.Y fun o => f (X o)) := by
  exact (ξ.fix _ (hf X hX)).mono fun ω ω' h => congrArg f h

def preimage_2 (ξ : approximation_data_field_sieve_construction w Γ) (f : Γ' → Γ) (hf : ∀ X : product_finite_type → Γ', uniform_random_variable X → uniform_random_variable fun o => f (X o)) :
    approximation_data_field_sieve_construction w Γ' where
  Y X := ξ.Y fun o => f (X o)
  eqv := pullback_eqv ξ f hf
  mean := pullback_mean_zero ξ f hf
  fix := pullback_fix ξ f hf

end Comap

section section_name_9

variable {Γ : Type} [Fintype Γ]

theorem sum_eqv (ξ y : approximation_data_field_sieve_construction w Γ) : Eqv fun X => ξ.Y X ⊞₂ y.Y X := by
  intro g X hX
  rw [smul_add_distributive, ξ.eqv g X hX, y.eqv g X hX]

theorem sum_mean_zero (ξ y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) : (ξ.Y X ⊞₂ y.Y X).step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, ξ.mean X hX, y.mean X hX, add_zero]

theorem sum_fix (ξ y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) : stabilizer_of_coloring X (ξ.Y X ⊞₂ y.Y X) := by
  exact add_preserves_property_product_equivariance (ξ.fix X hX) (y.fix X hX)

def cycle_add (ξ y : approximation_data_field_sieve_construction w Γ) : approximation_data_field_sieve_construction w Γ where
  Y X := ξ.Y X ⊞₂ y.Y X
  eqv := sum_eqv ξ y
  mean := sum_mean_zero ξ y
  fix := sum_fix ξ y

end section_name_9

end approximation_data_field_sieve_construction

def _root_.additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction {ω : prime_weight_structure} {q : ℕ} [NeZero q] {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (J : w.approximation_structure_field_sieve_construction ω q n a R B e τ ε) : approximation_data_field_sieve_construction w (ZMod q) where
  Y := J.Y
  eqv := J.eqv
  mean := J.mean
  fix := J.fix

end spectral_character_approximation
