import Proofs.indexed_element_transference
import Proofs.exact_normal_sieve_structure
import Proofs.equidistribution_teichmuller

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula search_witness ultrafilter_data relative_rank_complement)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (filtered_measure_data full_setup_structure sieve_parameter_conditions cell_lifting_data lifted_basis_structure alg_hom_rename gen_set_at_j finset_sum_zf main_approximation_theorem_unitary_approximation_setup exists_partition_with_volume_bound eventually_nonempty_extension_unitary_approximation_setup_2 nonempty_truncation_existence expression_node_count node_count_map_invariant
  node_count_at_least_one)

structure transference_struct : Prop where
  sM_eval : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ} {E : is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)}
    (d : filtered_measure_data ζ κ (alg_hom_rename dep) E) {σ : ℝ} {s : ultrafilter_data} {P : sieve_parameter_conditions}, Nonempty (partition_block dep) → P.A = s.A * σ →
      (ultrafilter_data.M dep s (V := ι → ZMod (p ^ n))).eval (apply_step_to_walk ζ E σ) = d.is_isometric_embedding_convex_comb.M P
  s_eval : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ} {E : is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)}
    (d : filtered_measure_data ζ κ (alg_hom_rename dep) E) {σ : ℝ} {s : ultrafilter_data} {P : sieve_parameter_conditions}, Nonempty (partition_block dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
      (ultrafilter_data.computable_with_exp_bound dep s (V := ι → ZMod (p ^ n))).eval (apply_step_to_walk ζ E σ) = d.is_isometric_embedding_convex_comb.computable_with_exp_bound P
  sS_t_eval : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ} {E : is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)}
    (d : filtered_measure_data ζ κ (alg_hom_rename dep) E) {σ : ℝ} {s : ultrafilter_data} {P : sieve_parameter_conditions}, Nonempty (partition_block dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (z : ι → ZMod (p ^ n)) (T : Finset ι) (θ : ℝ),
      (ultrafilter_data.S dep s (.t z T θ)).eval (apply_step_to_walk ζ E σ) =
        d.is_isometric_embedding_convex_comb.M P ⊓ d.is_isometric_embedding_convex_comb.Y (fun β => ((z β.1.1).val : ℤ)) (finset_sum_zf (gen_set_at_j dep T)) 0
          ((gen_set_at_j dep T).card * P.A - θ * P.N) ⊔ d.is_isometric_embedding_convex_comb.computable_with_exp_bound P
  sS_c_eval : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ} {E : is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)}
    (d : filtered_measure_data ζ κ (alg_hom_rename dep) E) {σ : ℝ} {s : ultrafilter_data} {P : sieve_parameter_conditions}, Nonempty (partition_block dep) → P.A = s.A * σ → P.N = s.N * σ →
      P.Δ = s.ε * P.N →
    ∀ (ω : ι → ℝ≥0) (γ : ℝ),
      (ultrafilter_data.S dep s (V := ι → ZMod (p ^ n)) (.c ω γ)).eval (apply_step_to_walk ζ E σ) =
        d.is_isometric_embedding_convex_comb.M P ⊓ d.is_isometric_embedding_convex_comb.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.is_isometric_embedding_convex_comb.computable_with_exp_bound P
  zmod_reduction_cell_eval_decomposition_2 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] {n : ℕ},
    (∀ l, dep l ≤ n) → ∀ (y : ι → ℤ) (w : ι → ℝ) (θ : ℝ),
      module_map_teichmuller.graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) y) w θ =
        module_map_teichmuller.graded_ideal_witt_constructions.comap_submodule_graded_ideal_witt_constructions dep (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          (module_map_teichmuller.graded_ideal_witt_constructions.int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun l => (((y l : ZMod (p ^ n))).val : ℤ)) w θ

section Prime
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ : ℝ}
  {E : is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)} (d : filtered_measure_data ζ κ (alg_hom_rename dep) E) {P : sieve_parameter_conditions}

variable (ok : P.valid_encoding_structure_conditional_midpoint_protocol (alg_hom_rename dep) κ) (h_k_g_snd : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : cell_lifting_data d.is_isometric_embedding_convex_comb P D}
  (h : lifted_basis_structure p (dep := dep) m.a.T D P.N)
abbrev packaged_transference_data : full_setup_structure dep := ⟨p, W.M, κ, d.is_isometric_embedding_convex_comb, P, ok, D, m, h_k_g_snd, h⟩

end Prime

end bounded_height_framework.G
