import Proofs.diophantine_axiom_framework
import Proofs.derivation_subring_coefficients
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace ideal_saturation_main_theorems

namespace valuation_integral_decomposition
variable {s n : ℕ} {k L : Type} [Field k] [Field L] [Algebra k L]

theorem taylor_coeff_in_submodule (O : ValuationSubring L) (G : approximate_eigen_valuation s n L) (hG : ∀ α, G.coeff α ∈ O) (i j : Fin n)
    (α : tree_node_tree_pullback_submodule s n →₀ ℕ) : (∑ l, X (l, j) * pderiv (l, i) G).coeff α ∈ O := by
  classical
  rw [coeff_sum]
  refine sum_mem fun l _ => ?_
  rw [coeff_X_mul']
  split_ifs
  · rw [coeff_pderiv]
    exact mul_mem (hG _) (add_mem (natCast_mem O _) (one_mem O))
  · exact zero_mem O

theorem coeff_subst_linear_deriv (Y : Matrix (Fin n) (Fin n) L) (G : approximate_eigen_valuation s n L) (α : tree_node_tree_pullback_submodule s n →₀ ℕ) :
    (matrix_differential_operator_ideal_saturation_main_theorems Y G).coeff α = ∑ r : Fin n × Fin n, (∑ l, X (l, r.2) * pderiv (l, r.1) G).coeff α * Y r.1 r.2 := by
  rw [matrix_differential_operator_ideal_saturation_main_theorems, Fintype.sum_prod_type, Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, coeff_C_mul, mul_comm]

theorem coeff_subst_derivation (D : Derivation k L L) (g : Matrix (Fin n) (Fin n) L) (F : approximate_eigen_valuation s n L)
    (γ : tree_node_tree_pullback_submodule s n →₀ ℕ) : (matrix_substitution_polynomial g (derivation_coefficient_map_ideal_saturation_main_theorems D F)).coeff γ =
      ∑ β ∈ F.support, (matrix_substitution_polynomial g (monomial β (1 : L))).coeff γ * D (F.coeff β) := by
  unfold derivation_coefficient_map_ideal_saturation_main_theorems matrix_substitution_polynomial
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have e : (monomial β (D (F.coeff β)) : approximate_eigen_valuation s n L) = D (F.coeff β) • monomial β (1 : L) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, coeff_smul, smul_eq_mul, mul_comm]

end valuation_integral_decomposition

theorem polynomial_action_implies_derivation_control : polynomial_action_properties → derivation_coefficient_control := by
  classical
  intro pointwise_subset_of_family_eq s n k L _ _ _ O F g I hs hF
  obtain ⟨hg, hc, hd⟩ := hs
  have mem : ∀ P : approximate_eigen_valuation s n L, (∀ α, P.coeff α ∈ O) → ∀ α, (matrix_substitution_polynomial g.val P).coeff α ∈ O := fun P hP =>
    (pointwise_subset_of_family_eq s n L P).2.2.2.2.2.2.2.2.1 O.toSubring g.val hP fun i j => (hg i j).1
  have hG := mem F hF
  have hm : ∀ β γ : tree_node_tree_pullback_submodule s n →₀ ℕ, (matrix_substitution_polynomial g.val (monomial β (1 : L))).coeff γ ∈ O := fun β => mem _ fun α => by
    rw [coeff_monomial]
    split_ifs
    · exact one_mem O
    · exact zero_mem O
  obtain ⟨U, hU, hUT⟩ := derivation_frame_existence.galois_sum_bound_prop.orthogonal_matrix_property O (jacobian_coefficient_matrix I (matrix_substitution_polynomial g.val F)) (fun q r => valuation_integral_decomposition.taylor_coeff_in_submodule O _ hG r.1 r.2 (I q)) hd
  have commutator_N_d : ∀ (D : Derivation k L L) (P : approximate_eigen_valuation s n L) (α : tree_node_tree_pullback_submodule s n →₀ ℕ), (derivation_coefficient_map_ideal_saturation_main_theorems D P).coeff α = D (P.coeff α) :=
    fun D P => ((pointwise_subset_of_family_eq s n L P).2.2.2.2.2.2.2.2.2 k D).1
  have d0 : ∀ (D : Derivation k L L) q, (derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_substitution_polynomial g.val F)).coeff (I q) = 0 := fun D q => by
    obtain ⟨a, ha⟩ := hc q
    rw [commutator_N_d, ← ha, Derivation.map_algebraMap]
  have ch : ∀ D : Derivation k L L, derivation_coefficient_map_ideal_saturation_main_theorems D (matrix_substitution_polynomial g.val F) =
      matrix_substitution_polynomial g.val (derivation_coefficient_map_ideal_saturation_main_theorems D F) + matrix_differential_operator_ideal_saturation_main_theorems ((g⁻¹).val * g.val.map D) (matrix_substitution_polynomial g.val F) :=
    fun D => ((pointwise_subset_of_family_eq s n L F).2.2.2.2.2.2.2.2.2 k D).2.2.2 g
  have hy : ∀ (D : Derivation k L L) (r : Fin n × Fin n), ((g⁻¹).val * g.val.map D) r.1 r.2 =
      -∑ q, U r q * (matrix_substitution_polynomial g.val (derivation_coefficient_map_ideal_saturation_main_theorems D F)).coeff (I q) := fun D =>
    derivation_frame_existence.galois_sum_bound_prop.solve _ U hUT (fun r => ((g⁻¹).val * g.val.map D) r.1 r.2) (fun q => (matrix_substitution_polynomial g.val (derivation_coefficient_map_ideal_saturation_main_theorems D F)).coeff (I q))
      fun q => by
        have := d0 D q
        rw [ch, MvPolynomial.coeff_add, valuation_integral_decomposition.coeff_subst_linear_deriv] at this
        exact this
  refine ⟨fun α => ?_, fun D h0 i j => ?_, fun D Y hY => ?_⟩
  · refine ⟨fun β => (matrix_substitution_polynomial g.val (monomial β (1 : L))).coeff α - ∑ r : Fin n × Fin n,
      (∑ l, X (l, r.2) * pderiv (l, r.1) (matrix_substitution_polynomial g.val F)).coeff α * ∑ q, U r q * (matrix_substitution_polynomial g.val (monomial β (1 : L))).coeff (I q),
      fun β => sub_mem (hm β α) (sum_mem fun r _ => mul_mem (valuation_integral_decomposition.taylor_coeff_in_submodule O _ hG r.1 r.2 α)
        (sum_mem fun q _ => mul_mem (hU r q) (hm β _))), fun D => ?_⟩
    rw [← commutator_N_d, ch, MvPolynomial.coeff_add, valuation_integral_decomposition.coeff_subst_linear_deriv]
    simp only [hy, valuation_integral_decomposition.coeff_subst_derivation, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg]
    congr 2
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := F.support)]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  · have e : (g⁻¹).val * g.val.map D = 0 := by
      ext a b
      have := hy D (a, b)
      rw [h0] at this
      refine this.trans ?_
      simp [matrix_substitution_polynomial]
    have e2 : g.val.map D = 0 := by
      have : g.val * ((g⁻¹).val * g.val.map D) = g.val.map D := by
        rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
      rw [← this, e, Matrix.mul_zero]
    exact congrFun (congrFun e2 i) j
  · have e : ∀ r : Fin n × Fin n, Y r.1 r.2 = 0 := fun r => by
      have := derivation_frame_existence.galois_sum_bound_prop.solve _ U hUT (fun r => Y r.1 r.2) (fun _ => 0) (fun q => by
        have := d0 D q
        rw [hY, valuation_integral_decomposition.coeff_subst_linear_deriv] at this
        rw [zero_add]
        exact this) r
      simpa using this
    rw [hY]
    refine MvPolynomial.ext _ _ fun α => ?_
    rw [valuation_integral_decomposition.coeff_subst_linear_deriv]
    exact (Finset.sum_eq_zero fun r _ => by rw [e r, mul_zero]).trans (by simp)

end ideal_saturation_main_theorems
