module
public import Proofs.witt_vector_coeff_valuation
public import Proofs.witt_vector_evaluation_2
public import Auxiliary.witt_teichmuller_twist

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem teichmuller_scalar_extraction_height_and_lattice_definitions {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (x : S) (z : tree_truncation_data p ι S) (a : grid_index_type dep) :
    ev K dep (fun l => WittVector.teichmuller p x * z l) (monomial a 1) =
      x ^ Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) a * ev K dep z (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, valuation_weight_filtration.teichmuller_times_witt_coeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem weight_formula_constant_depth {ι : Type} {m : ℕ} (a : grid_index_type fun _ : ι => m + 1) :
    (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => p ^ v.1.2) a : ℝ) = dual_vector_sum_formula p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [dual_vector_sum_formula]
  | add a b ha hb =>
    have h1 : Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => p ^ v.1.2) (a + b) =
        Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => p ^ v.1.2) a +
          Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => p ^ v.1.2) b := map_add _ _ _
    have h2 : dual_vector_sum_formula p 1 (a + b) = dual_vector_sum_formula p 1 a + dual_vector_sum_formula p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [dual_vector_sum_formula, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, monomial_weight, Pi.one_apply, one_mul]
    push_cast
    field_simp
    ring

private theorem map_C_via_evaluation {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (w : tree_truncation_data p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep w : computable_with_exp_bound K dep →+* S) (WittVector.map (C : K →+* computable_with_exp_bound K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext n
  simp only [WittVector.map_coeff]
  exact (ev K dep w).commutes (c.coeff n)

theorem ev_witt_matrix_linear_map_commutes {m N : ℕ} (A : Matrix (Fin N) (Fin N) (WittVector p K)) {S : Type} [CommRing S]
    [Algebra K S] (w z : tree_truncation_data p (Fin N) S)
    (hw : ∀ l, ∑ j, WittVector.map (algebraMap K S) (A l j) * w j = z l) (P : computable_with_exp_bound K fun _ : Fin N => m + 1) :
    ev K (fun _ : Fin N => m + 1) w (ev K (fun _ : Fin N => m + 1) (matrix_witt_vector_evaluation p K m N A) P) =
      ev K (fun _ : Fin N => m + 1) z P := by
  rw [ev_map_commute (ev K (fun _ : Fin N => m + 1) w)]
  refine DFunLike.congr_fun (ev_congruent_mod_eq fun l => ?_) P
  show WittVector.truncate (m + 1) (WittVector.map (ev K (fun _ : Fin N => m + 1) w : computable_with_exp_bound K _ →+* S)
      (∑ j, WittVector.map (C : K →+* computable_with_exp_bound K fun _ : Fin N => m + 1) (A l j) * teichm_ller_lift p (fun _ : Fin N => m + 1) K j)) =
    WittVector.truncate (m + 1) (z l)
  rw [← hw l, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_mul, map_C_via_evaluation]
  congr 1
  exact truncate_map_ev_teichmuller (K := K) (dep := fun _ : Fin N => m + 1) w j

private theorem inverse_matrix_witt_vector_identity {N : ℕ} {A B : Matrix (Fin N) (Fin N) (WittVector p K)} (hAB : A * B = 1)
    {S : Type} [CommRing S] [Algebra K S] (z : tree_truncation_data p (Fin N) S) (l : Fin N) :
    ∑ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j k) * z k = z l := by
  have h1 : ∀ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j k) * z k =
      ∑ k, WittVector.map (algebraMap K S) (A l j * B j k) * z k := by
    intro j
    simp only [Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  have h2 : ∀ k, ∑ j, WittVector.map (algebraMap K S) (A l j * B j k) * z k =
      WittVector.map (algebraMap K S) ((A * B) l k) * z k := by
    intro k
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => h2 k, hAB]
  simp [Matrix.one_apply, apply_ite (WittVector.map (algebraMap K S)), ite_mul]
end

theorem teichmuller_ev_weighted_degree_identity : teichmuller_ev_weighted_degree := by
  intro p _ K _ N m P γ hP
  have key : ∀ a ∈ P.support,
      (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1) => p ^ v.1.2) a : ℝ) = γ * (p : ℝ) ^ m := by
    intro a ha
    have hd : dual_vector_sum_formula p 1 a = γ := by
      rw [weight_eq_submodule, mem_restrictSupport_iff] at hP
      exact hP (Finset.mem_coe.2 ha)
    rw [weight_formula_constant_depth, hd]
  refine ⟨⌊γ * (p : ℝ) ^ m⌋₊, fun hP0 => ?_, fun S _ _ z x => ?_⟩
  · obtain ⟨a, ha⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hP0)
    rw [← key a ha, Nat.floor_natCast]
  · have hW : ∀ a ∈ P.support,
        Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : Fin N => m + 1) => p ^ v.1.2) a = ⌊γ * (p : ℝ) ^ m⌋₊ := by
      intro a ha
      rw [← key a ha, Nat.floor_natCast]
    have hz : ∀ a ∈ P.support,
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) (monomial a (P.coeff a)) =
          x ^ ⌊γ * (p : ℝ) ^ m⌋₊ * ev K (fun _ : Fin N => m + 1) z (monomial a (P.coeff a)) := by
      intro a ha
      have hm : (monomial a (P.coeff a) : computable_with_exp_bound K fun _ : Fin N => m + 1) = P.coeff a • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, map_smul, teichmuller_scalar_extraction_height_and_lattice_definitions, hW a ha, mul_smul_comm]
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hz

theorem matrix_inverse_witt_evaluation_identity_height_and_lattice_definitions_3 : matrix_inverse_witt_evaluation_identity_height_and_lattice_definitions_2 := by
  intro p _ K _ _ m N homogeneous_approximation det_bound_divisibility S _ _ z P
  have hu : IsUnit homogeneous_approximation.det := WittVector.isUnit_of_coeff_zero_ne_zero _ det_bound_divisibility
  exact ev_witt_matrix_linear_map_commutes homogeneous_approximation⁻¹ _ z (inverse_matrix_witt_vector_identity (Matrix.nonsing_inv_mul homogeneous_approximation hu) z) P

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
