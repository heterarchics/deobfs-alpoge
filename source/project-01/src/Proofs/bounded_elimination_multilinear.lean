import Proofs.multilinear_constraint_system
import Proofs.ideal_homogeneous_separation
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace parametrization_bound_main_framework.bounded_elimination_multilinear
open MvPolynomial Submodule Sum transcendence_bounded_freeness.weighted_family
noncomputable section
variable {Q L ι α β : Type} [Field Q] [Field L] [Algebra Q L] [Fintype ι] [Fintype α] [Fintype β] [DecidableEq ι] [DecidableEq β]
  {d δ t : ℕ} {x : ι → L} {ψ : α → L} {χ : β → L} {a₀ : α}
theorem val_surjective_onto_L (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) (h0 : ψ a₀ ≠ 0) {u : L} (h : ∀ a, u * ψ a ∈ probability_x Q x ψ) :
    O.valuation u ≤ sup_valuation_of_finite_family O x := by
  obtain ⟨m, m0, e⟩ := max_valuation_attained_norm_and_integral_dependence O (Function.ne_iff.2 ⟨a₀, h0⟩)
  have := sup_column_spans_le O hO (h m) (β := sup_valuation_of_finite_family O x * O.valuation (ψ m)) fun p => by
    rw [map_mul, ← e]; exact mul_le_mul' (each_coord_bounded_by_max O x _) (each_coord_bounded_by_max O ψ _)
  rw [map_mul] at this
  exact le_of_mul_le_mul_right this (zero_lt_iff.2 ((map_ne_zero _).2 m0))
theorem valuation_of_polynomial_eval_bound_bounded_elimination_multilinear (O : ValuationSubring L) (hO : ∀ c, algebraMap Q L c ∈ O) (c : (Fin d → ι) → Q) (u : ι → L) :
    O.valuation (eval_option_pl_u (algebraMap Q L ∘ c) u) ≤ sup_valuation_of_finite_family O u ^ d :=
  sup_column_spans_le O hO ((span_power_as_products u).le (mem_span_power_iff.2 ⟨c, rfl⟩)) fun ω => by
    rw [map_prod]
    exact (Finset.prod_le_pow_card _ _ _ fun k _ => each_coord_bounded_by_max O u _).trans_eq (by simp)
theorem non_degeneracy_transfer_matrix_transcendence {B : Matrix β β Q} (h : B.det ≠ 0) (ind : LinearIndependent Q χ) : (LinearIndependent Q fun a => ∑ l, B a l • χ l) ∧
    span Q (Set.range fun a => ∑ l, B a l • χ l) = span Q (Set.range χ) :=
  ⟨Fintype.linearIndependent_iff.2 fun g z => congrFun (Matrix.eq_zero_of_vecMul_eq_zero h
    (_root_.funext (Fintype.linearIndependent_iff.1 ind _ ((swap_flag g B χ).symm.trans z)))),
    le_antisymm (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact (mem_span_range_iff_exists_fun Q).2 ⟨_, rfl⟩))
      (Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact invertible_matrix_entry_in_span h χ a))⟩

theorem index_type_constructor [IsAlgClosed Q] [Nonempty ι] (φ : L →ₐ[Q] L) (h0 : ψ a₀ ≠ 0) (ind : LinearIndependent Q χ)
    (hm : span Q (Set.range χ) = probability_x Q x ψ) {f : ι → (Fin δ → ι) → Q} (hF : ∀ i, eval_option_pl_u (algebraMap Q L ∘ f i) x = φ (x i))
    (max_valuation : ∀ V : Submodule Q L, (∀ a ∈ V, ∀ O : ValuationSubring L, (∀ c, algebraMap Q L c ∈ O) → O.valuation a ≤ sup_valuation_of_finite_family O x) →
      V.map φ.toLinearMap ≤ V ^ δ → V ≤ span Q (Set.range x))
    {y : good_data_structure_galois_lattice_torsion ι α β δ t → Q} (e0 : ∀ k, mu_prime_at_base a₀ y k = 0) (e : ∀ k, E a₀ (algebraMap Q L ∘ y) ψ χ (φ ∘ χ) k = 0) :
    ∃ (g : Matrix ι ι Q) (c : Q) (u : ι → L), g.det ≠ 0 ∧ c ≠ 0 ∧ ∀ i, ∑ j, g i j • x j = u i ∧
      φ (u i) = algebraMap Q L c * d_dx2 (algebraMap Q L ∘ y) u i ∧
      u i ^ (t + δ) = ∑ j, degree_sequence (algebraMap Q L ∘ y) u i j * d_dx2 (algebraMap Q L ∘ y) u j := by
  have e' := fun k => constraint_E_scaling_invariance a₀ _ (e k) 1 (ψ a₀)⁻¹ (φ (ψ a₀)⁻¹)
  have w : ∀ i, φ (psi_alpha a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) i) = psi_alpha a₀ (algebraMap Q L ∘ y) (φ (ψ a₀)⁻¹ • φ ∘ χ) i := fun i => by
    rw [linear_combination_commutes_with_ring_map_bounded_elimination_multilinear]; congr 1 <;> funext k <;> simp
  have h1 : ∀ i a, psi_alpha a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) i * ψ a = ∑ l, y (inl (i, a, l)) • χ l := fun i a => by
    have := sub_eq_zero.1 (e (inl (i, a)))
    rw [linear_combination_scales, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm _ (ψ a), this, inv_mul_cancel_left₀ h0]
    exact Finset.sum_congr rfl fun _ _ => (Algebra.smul_def _ _).symm
  have phi_preserves_sum_condition := fun i j => sub_eq_zero.1 (e' (inr (inl (i, j))))
  have bounded_rational_projection_from_linear_map := fun i => sub_eq_zero.1 (e' (inr (inr i)))
  simp only [← w] at phi_preserves_sum_condition
  clear e' w e
  generalize psi_alpha a₀ (algebraMap Q L ∘ y) ((ψ a₀)⁻¹ • χ) = u at h1 phi_preserves_sum_condition bounded_rational_projection_from_linear_map
  have h2 : ∀ i a, u i * ψ a ∈ probability_x Q x ψ := fun i a => hm.le ((mem_span_range_iff_exists_fun Q).2 ⟨_, (h1 i a).symm⟩)
  have h3 : probability_x Q x ψ ≤ probability_x Q u ψ := hm.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    refine (mem_span_range_iff_exists_fun Q).2 ⟨fun p => y (inr (inl (l, p))), ?_⟩
    simp only [h1, swap_flag, fun l' => sub_eq_zero.1 (e0 (inl (l, l')))]
    simp))
  have h4 : ∀ v : ι → Q, ∑ i, v i • u i = 0 → v = 0 := fun v z => _root_.funext fun j => by
    have a := Fintype.linearIndependent_iff.1 ind (fun l => ∑ i, v i * y (inl (i, a₀, l))) (by
      simp only [← swap_flag, ← h1, ← smul_mul_assoc, ← Finset.sum_mul, z, zero_mul])
    have b : ∑ l, y (inr (inr (inl (j, l)))) * ∑ i, v i * y (inl (i, a₀, l)) = v j := by
      simp only [Finset.mul_sum, mul_left_comm _ (v _)]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, fun i => sub_eq_zero.1 (e0 (inr (j, i)))]
      simp
    simpa [a] using b.symm
  have u0 : u ≠ 0 := fun z => one_ne_zero (h4 1 (by simp [z]))
  have pair_zero_eq_eq : d_dx2 (algebraMap Q L ∘ y) u ≠ 0 := fun z => u0 (_root_.funext fun i => eq_zero_of_pow_eq_zero ((bounded_rational_projection_from_linear_map i).trans (by simp [z])))
  obtain ⟨m, hm0⟩ := Function.ne_iff.1 pair_zero_eq_eq
  have hc : ∀ i, φ (u i) = φ (u m) / d_dx2 (algebraMap Q L ∘ y) u m * d_dx2 (algebraMap Q L ∘ y) u i := fun i => by
    rw [div_mul_eq_mul_div, eq_div_iff hm0, mul_comm, phi_preserves_sum_condition, mul_comm]
  obtain ⟨c, q⟩ := const (Q := Q) (r := φ (u m) / d_dx2 (algebraMap Q L ∘ y) u m) fun O hO => by
    obtain ⟨n, n0, en⟩ := max_valuation_attained_norm_and_integral_dependence O pair_zero_eq_eq
    obtain ⟨s, s0, e_operator_linear_combination⟩ := max_valuation_attained_norm_and_integral_dependence O u0
    have a1 : O.valuation (φ (u n)) ≤ sup_valuation_of_finite_family O (φ ∘ x) := val_surjective_onto_L (ψ := φ ∘ ψ) O hO ((map_ne_zero φ).2 h0) fun a => by
      obtain ⟨r, hr⟩ := (mem_span_range_iff_exists_fun Q).1 (h2 n a)
      exact (mem_span_range_iff_exists_fun Q).2 ⟨r, by simpa using congrArg φ hr⟩
    have a2 : sup_valuation_of_finite_family O (φ ∘ x) ≤ sup_valuation_of_finite_family O x ^ δ := Finset.sup_le fun i _ => (congrArg _ (hF i)).ge.trans (valuation_of_polynomial_eval_bound_bounded_elimination_multilinear O hO _ x)
    have a3 : sup_valuation_of_finite_family O x ≤ sup_valuation_of_finite_family O u := Finset.sup_le fun i _ => val_surjective_onto_L O hO h0 fun a => h3 (subset_span ⟨(i, a), rfl⟩)
    have a_le_t_minus_invR_times_J_with_Q : sup_valuation_of_finite_family O u ^ t * sup_valuation_of_finite_family O u ^ δ ≤ sup_valuation_of_finite_family O u ^ t * sup_valuation_of_finite_family O (d_dx2 (algebraMap Q L ∘ y) u) := by
      rw [← pow_add]
      refine (congrArg (· ^ (t + δ)) e_operator_linear_combination).trans_le (((map_pow _ _ _).symm.trans (congrArg _ (bounded_rational_projection_from_linear_map s))).trans_le
        (Valuation.map_sum_le _ fun j _ => (map_mul _ _ _).trans_le (mul_le_mul' ?_ (each_coord_bounded_by_max O _ j))))
      exact valuation_of_polynomial_eval_bound_bounded_elimination_multilinear O hO (fun ω => y (inr (inr (inr (inr (s, j, ω)))))) u
    have iterated_double_bound_ackermann_five := a1.trans (a2.trans ((pow_le_pow_left' a3 δ).trans (le_of_mul_le_mul_left a_le_t_minus_invR_times_J_with_Q (pow_pos (max_valuation_positive_norm_and_integral_dependence O u0) t))))
    rw [en, hc n, map_mul] at iterated_double_bound_ackermann_five
    exact (O.valuation_le_one_iff _).1 ((mul_le_iff_le_one_left (zero_lt_iff.2 ((map_ne_zero _).2 n0))).1 iterated_double_bound_ackermann_five)
  rw [← q] at hc
  have h5 := max_valuation (span Q (Set.range u)) (fun a z O hO => sup_column_spans_le O hO z fun i => val_surjective_onto_L O hO h0 (h2 i)) (by
    rw [map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine (congrArg (· ∈ span Q (Set.range u) ^ δ) ((hc i).trans (Algebra.smul_def _ _).symm)).mpr (smul_mem _ _ ?_)
    exact mem_span_power_iff.2 ⟨fun ω => y (inr (inr (inr (inl (i, ω))))), rfl⟩)
  choose g hg using fun i => (mem_span_range_iff_exists_fun Q).1 (h5 (subset_span ⟨i, rfl⟩))
  refine ⟨g, c, u, fun z => ?_, fun z => u0 (_root_.funext fun i => (map_eq_zero φ).1 ((hc i).trans (by simp [z]))),
    fun i => ⟨hg i, hc i, bounded_rational_projection_from_linear_map i⟩⟩
  obtain ⟨v, v0, ratio_le_sum_cross⟩ := Matrix.exists_vecMul_eq_zero_iff.2 z
  have : ∀ j, ∑ i, v i * g i j = 0 := congrFun ratio_le_sum_cross
  exact v0 (h4 v (by simp only [← hg, swap_flag, this, zero_smul, Finset.sum_const_zero]))

end
end parametrization_bound_main_framework.bounded_elimination_multilinear
