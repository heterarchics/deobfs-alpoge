module
public import Proofs.spectral_frame_parameters
public import Proofs.product_equivariance_map
import Proofs.product_metric_decomp
import Proofs.fiber_cardinality_sieve
import Proofs.crt_decomposition_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_frame_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' ceiling_of_N : σ → ℕ)

abbrev jacobian_chart_compatibility_lifting : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (ceiling_of_N k.1.1)

abbrev weight_function_bounds : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def lifted_one_point_eval (p : jacobian_chart_compatibility_lifting N ch q ceiling_of_N × weight_function_bounds N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((ceiling_of_N k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (ceiling_of_N α)]

abbrev decomposition_data_support_decomposition_orthogonality : Type := ∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (ceiling_of_N k.1.1) × ZMod (q' k.1.1)

def crt_triple_reconstruct (x : (jacobian_chart_compatibility_lifting N ch q ceiling_of_N × weight_function_bounds N ch q q') × decomposition_data_support_decomposition_orthogonality N ch q' ceiling_of_N) :
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) := fun k =>
  if h : k.1 ∈ ch then ((x.1.1 ⟨k, h⟩).1, (x.1.1 ⟨k, h⟩).2, x.1.2.1 ⟨k, h⟩)
  else (x.1.2.2 ⟨k, h⟩, (x.2 ⟨k, h⟩).1, (x.2 ⟨k, h⟩).2)

def crt_triple_equiv : (jacobian_chart_compatibility_lifting N ch q ceiling_of_N × weight_function_bounds N ch q q') × decomposition_data_support_decomposition_orthogonality N ch q' ceiling_of_N ≃
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) where
  toFun := crt_triple_reconstruct N ch q q' ceiling_of_N
  invFun v := ((fun k => ((v k.1).1, (v k.1).2.1), (fun k => (v k.1).2.2, fun k => (v k.1).1)),
    fun k => ((v k.1).2.1, (v k.1).2.2))
  left_inv x := by
    obtain ⟨⟨c, z₁, z₂⟩, f⟩ := x
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> funext k <;> simp [crt_triple_reconstruct, k.2]
  right_inv v := by
    funext k
    by_cases h : k.1 ∈ ch <;> simp [crt_triple_reconstruct, h]

def pre {w : main_construction_data_additive_combinatorics_sieve} (y : approximation_data_field_sieve_construction w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) (C : product_finite_type → jacobian_chart_compatibility_lifting N ch q ceiling_of_N)
    (Z : product_finite_type → weight_function_bounds N ch q q') : w.A.M.F :=
  y.Y (fun o => lifted_one_point_eval N ch q q' ceiling_of_N (C o, Z o)) ⊞₂ ρ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C

theorem list_decoding_error_bound_2 (w : main_construction_data_additive_combinatorics_sieve) (C : product_finite_type → jacobian_chart_compatibility_lifting N ch q ceiling_of_N) (Z : product_finite_type → weight_function_bounds N ch q q') (h : uniform_random_variable (shifted_pair C Z)) :
    ∃ (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1))
      (X' : ∀ k : σ × Fin N, product_finite_type → ZMod (q' k.1)),
      uniform_random_variable (fun ω k => (X₁ k ω, E k ω, X' k ω)) ∧
      (∀ k ω, lifted_one_point_eval N ch q q' ceiling_of_N (C ω, Z ω) k = combine_zmod_values ch X₁ E X' k ω) ∧
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant C = w.build_mf_from_x1_e ch X₁ E ∧
      (∀ k (hk : k.1 ∈ ch) ω, X₁ k ω = (C ω ⟨k, hk⟩).1 ∧ E k ω = (C ω ⟨k, hk⟩).2 ∧ X' k ω = (Z ω).1 ⟨k, hk⟩) ∧
      ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩ := by
  haveI : Nonempty (decomposition_data_support_decomposition_orthogonality N ch q' ceiling_of_N) := ⟨fun _ => (0, 0)⟩
  obtain ⟨F, hF, hind⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (decomposition_data_support_decomposition_orthogonality N ch q' ceiling_of_N) h.1
  have hT : uniform_random_variable fun ω => crt_triple_reconstruct N ch q q' ceiling_of_N ((C ω, Z ω), F ω) :=
    independent_family_measure.indep_equiv_map (indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h, hF, hind.symm⟩) (crt_triple_equiv N ch q q' ceiling_of_N)
  set T : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) :=
    fun k ω => crt_triple_reconstruct N ch q q' ceiling_of_N ((C ω, Z ω), F ω) k with ht_def
  have h_ae_linear : mutually_independent T := (indep_pi_iff.1 hT).2
  let g : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (ceiling_of_N k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (ceiling_of_N k.1) :=
    fun k x => if k.1 ∈ ch then (x.1, x.2.1) else (0, 0)
  have hV : mutually_independent fun k => g k ∘ T k := additive_combinatorics_sieve.injective_map_composition h_ae_linear g
  have hL : ∀ k, Loc (g k ∘ T k) := hV.1
  refine ⟨fun k ω => (T k ω).1, fun k ω => (T k ω).2.1, fun k ω => (T k ω).2.2, hT, ?_, ?_, ?_, ?_⟩
  · intro k ω
    by_cases hk : k.1 ∈ ch <;> simp [lifted_one_point_eval, combine_zmod_values, T, crt_triple_reconstruct, hk]
  · obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hV
      (x := fun k => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (g k ∘ T k)) fun k => ⟨loc_implies_of_construction (hL k), W_Z_satisfies_predicate (hL k)⟩
    have h_lift_preserves_pair : ∀ k, k.1 ∈ ch → shifted_pair (fun ω => (T k ω).1) (fun ω => (T k ω).2.1) = g k ∘ T k :=
      fun k hk => funext fun ω => by simp [g, hk]
    have h_sum_elim_eq : (fun k : σ × Fin N =>
        if k.1 ∈ ch then kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (fun ω => (T k ω).1) (fun ω => (T k ω).2.1)) else 0) =
        fun k => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (g k ∘ T k) := by
      funext k
      by_cases hk : k.1 ∈ ch
      · rw [if_pos hk, h_lift_preserves_pair k hk]
      · rw [if_neg hk]
        have hc : g k ∘ T k = fun _ => ((0 : ZMod (q k.1)), (0 : ZMod (ceiling_of_N k.1))) :=
          funext fun ω => by simp [g, hk]
        rw [hc, W_const_eq_zero]
    unfold main_construction_data_additive_combinatorics_sieve.build_mf_from_x1_e
    rw [crt_decomposition_independence_2.filter_sum_eq_if_sum cone_indep_bounds (fun k : σ × Fin N => k.1 ∈ ch) fun k hk => by rw [h_lift_preserves_pair k hk]; exact hmem k,
      h_sum_elim_eq, additive_combinatorics_sieve.product_of_local_spaces w.A hV hL]
    refine entropy_decomposition_determinant.probabilistic_independence_bounds.W_eq_of_mutual_equiv ?_ ?_
    · intro ω ω' e
      funext k
      have hk := congrFun e k.1
      simpa [g, T, crt_triple_reconstruct, k.2] using hk
    · intro ω ω' e
      funext k
      by_cases hk : k.1 ∈ ch
      · simp [g, T, crt_triple_reconstruct, hk, e]
      · simp [g, hk]
  · intro k hk ω
    simp [T, crt_triple_reconstruct, hk]
  · intro k hk ω
    simp [T, crt_triple_reconstruct, hk]

end spectral_character_approximation.crt_frame_approximation
