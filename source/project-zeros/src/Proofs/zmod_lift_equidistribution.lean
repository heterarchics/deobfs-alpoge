module

public import Proofs.filter_construction_orthogonality
public import Proofs.action_distance_zmod_shift
import Proofs.uniform_random_var_equiv
import Proofs.kernel_equivariance_local
import Proofs.independent_family_props
import Proofs.joint_measure_shifts
import Proofs.distance_correction_invariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

section permutation_encoding_structure

variable {σ : Type}

def lift {q : σ → ℕ} (Z : ∀ α, ZMod (q α)) : σ → ℤ := fun α => ((Z α).val : ℤ)

def add_int_to_zmod {q : σ → ℕ} (A : ∀ α, ZMod (q α)) (x : σ → ℤ) : ∀ α, ZMod (q α) :=
  fun α => A α + ((x α : ℤ) : ZMod (q α))

variable {Φ : Type} {r : ℕ}

def apply_sieve_equidistribution (v : option_int_type) (x : Φ × Fin (r + 1) → ℤ) : Φ × Fin (r + 1) → ℤ :=
  fun p => filter_transform v (fun l => x (p.1, l)) p.2

def restrict_zmod_family {q : Φ × Fin (r + 1) → ℕ} (i : ℕ) (A : ∀ α, ZMod (q α)) :
    ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, ZMod (q (p.1, p.2.1)) :=
  fun p => A (p.1, p.2.1)

def restrict_index_to_le_i (i : ℕ) (x : Φ × Fin (r + 1) → ℤ) : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => x (p.1, p.2.1)

end permutation_encoding_structure

section Entry

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def lifted_mean_field (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (X : product_finite_type → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : w.A.M.F :=
  Y.Y (fun o => add_int_to_zmod (X o).2 (apply_sieve_equidistribution v (lift (X o).1))) ⊞₂
    (span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2) ⊞₂
      ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (X o).2)

theorem property_of_swap (v : option_int_type) :
    uniform_fiber_cardinality fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => add_int_to_zmod a.2 (apply_sieve_equidistribution v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // add_int_to_zmod a.2 (apply_sieve_equidistribution v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((apply_sieve_equidistribution v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [add_int_to_zmod]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [add_int_to_zmod] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem lifted_field_is_equivalent (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    Eqv (lifted_mean_field (q' := q') v ρ₀ Y) := by
  intro g X hX
  have hu : uniform_random_variable fun o => add_int_to_zmod (X o).2 (apply_sieve_equidistribution v (lift (X o).1)) := hX.comp (property_of_swap v)
  have hL : ∀ i, Loc fun o => restrict_zmod_family i (X o).2 := fun i => hX.1.comp fun x => restrict_zmod_family i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have hB : g • span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2) =
      span_of_finset_pairwise (Finset.range r) (fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (loc_action g X o).2) := by
    rw [smul_finite_sum]
    exact finset_sum_congr_modular_pair_constructions fun i _ => W_equivariance g (hL i)
  simp only [lifted_mean_field]
  rw [smul_add_distributive, smul_add_distributive, hB, smul_comm, W_equivariance g hL2, Y.eqv g _ hu]
  rfl

theorem lifted_field_mean_zero (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (X : product_finite_type → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : uniform_random_variable X) :
    (lifted_mean_field v ρ₀ Y X).step_mean = 0 := by
  have hu : uniform_random_variable fun o => add_int_to_zmod (X o).2 (apply_sieve_equidistribution v (lift (X o).1)) := hX.comp (property_of_swap v)
  have hL : ∀ i, Loc fun o => restrict_zmod_family i (X o).2 := fun i => hX.1.comp fun x => restrict_zmod_family i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  simp only [lifted_mean_field]
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, Y.mean _ hu, additive_combinatorics_sieve.sum_zero_mean, (loc_implies_of_construction hL2).step_mean,
    Finset.sum_eq_zero fun i _ => (loc_implies_of_construction (hL i)).step_mean]
  simp

theorem lifted_field_fixed_point (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α)))
    (X : product_finite_type → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : uniform_random_variable X) :
    stabilizer_of_coloring X (lifted_mean_field v ρ₀ Y X) := by
  have hu : uniform_random_variable fun o => add_int_to_zmod (X o).2 (apply_sieve_equidistribution v (lift (X o).1)) := hX.comp (property_of_swap v)
  have hL : ∀ i, Loc fun o => restrict_zmod_family i (X o).2 := fun i => hX.1.comp fun x => restrict_zmod_family i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have h₁ : stabilizer_of_coloring X (Y.Y fun o => add_int_to_zmod (X o).2 (apply_sieve_equidistribution v (lift (X o).1))) :=
    (Y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : stabilizer_of_coloring X (span_of_finset_pairwise (Finset.range r) fun i => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => restrict_zmod_family i (X o).2) := by
    intro g hg
    rw [smul_finite_sum]
    exact finset_sum_congr_modular_pair_constructions fun i _ => ((W_Z_satisfies_predicate (hL i)).mono fun ω ω' h => by simp only [h]) g hg
  have h₃ : stabilizer_of_coloring X (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (X o).2) :=
    (W_Z_satisfies_predicate hL2).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  simp only [lifted_mean_field]
  rw [smul_add_distributive, smul_add_distributive, smul_comm, h₁ g hg, h₂ g hg, h₃ g hg]

def mk_lifted_product_field (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) :
    approximation_data_field_sieve_construction w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y := lifted_mean_field v ρ₀ Y
  eqv := lifted_field_is_equivalent v ρ₀ Y
  mean := lifted_field_mean_zero v ρ₀ Y
  fix := lifted_field_fixed_point v ρ₀ Y

variable (q') in
def indicator_map (v : option_int_type) (ρ₀ : ℝ≥0) (Y : approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) : approximation_data_field_sieve_construction w (∀ α, ZMod (q' α)) :=
  matrix_word_data.push (mk_lifted_product_field v ρ₀ Y)

end Entry

section h_section_6

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def tower_mean_field (v : option_int_type) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : product_finite_type → Γ) : w.A.M.F :=
  (make_filter_object (w := w) m v T).Y X ⊞₂ ρ₀ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => T (X o)

theorem tower_field_is_equivalent (v : option_int_type) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    Eqv (tower_mean_field (w := w) v ρ₀ T) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [tower_mean_field]
  rw [smul_add_distributive, smul_comm, W_equivariance g hL, (make_filter_object (w := w) m v T).eqv g X hX]
  rfl

theorem tower_field_mean_zero (v : option_int_type) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    (tower_mean_field (w := w) v ρ₀ T X).step_mean = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [tower_mean_field]
  rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (make_filter_object (w := w) m v T).mean X hX, (loc_implies_of_construction hL).step_mean, mul_zero, add_zero]

theorem tower_field_fixed_point (v : option_int_type) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    stabilizer_of_coloring X (tower_mean_field (w := w) v ρ₀ T X) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h₁ := (make_filter_object (w := w) m v T).fix X hX
  have h₂ : stabilizer_of_coloring X (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => T (X o)) := (W_Z_satisfies_predicate hL).mono fun ω ω' h => congrArg T h
  intro g hg
  simp only [tower_mean_field]
  rw [smul_add_distributive, smul_comm, h₁ g hg, h₂ g hg]

variable (m) in
def mk_tower_field (v : option_int_type) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) : approximation_data_field_sieve_construction w Γ where
  Y := tower_mean_field v ρ₀ T
  eqv := tower_field_is_equivalent v ρ₀ T
  mean := tower_field_mean_zero v ρ₀ T
  fix := tower_field_fixed_point v ρ₀ T

def truncate_tower_map {r : ℕ} (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ) : Γ → Φ × Fin (m + 1) → ℤ :=
  fun γ p => T γ (p.1, Fin.castLE (Nat.succ_le_succ hm) p.2)

end h_section_6

section section_proof

variable {Γ Θ : Type} [Fintype Γ]

theorem scaled_tower_is_equivalent (c : ℝ≥0) (T : Γ → Θ) : Eqv fun X : product_finite_type → Γ => c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => T (X o) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [smul_comm, W_equivariance g hL]
  rfl

theorem scaled_tower_mean_zero_sieve_equidistribution (c : ℝ≥0) (T : Γ → Θ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    (c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => T (X o)).step_mean = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (loc_implies_of_construction hL).step_mean, mul_zero]

theorem scaled_transform_satisfies_property (c : ℝ≥0) (T : Γ → Θ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    stabilizer_of_coloring X (c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => T (X o)) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h : stabilizer_of_coloring X (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => T (X o)) := (W_Z_satisfies_predicate hL).mono fun ω ω' h => congrArg T h
  intro g hg
  rw [smul_comm, h g hg]

def scaled_transform_bundle (c : ℝ≥0) (T : Γ → Θ) : approximation_data_field_sieve_construction w Γ where
  Y X := c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => T (X o)
  eqv := scaled_tower_is_equivalent c T
  mean := scaled_tower_mean_zero_sieve_equidistribution c T
  fix := scaled_transform_satisfies_property c T

end section_proof

end spectral_character_approximation.sieve_equidistribution
