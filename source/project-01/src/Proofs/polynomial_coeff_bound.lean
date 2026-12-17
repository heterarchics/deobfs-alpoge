import Proofs.matrix_poly_differential_ops
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E.coefficient_bound_arithmetic_2
open MvPolynomial
noncomputable section
variable {σ : Type}
def bounded_mv_polynomial_norm (A : ℝ) (P : MvPolynomial σ ℂ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (m : ι → σ →₀ ℕ) (c : ι → ℂ), P = ∑ i, monomial (m i) (c i) ∧ ∑ i, ‖c i‖ ≤ A
variable {A B : ℝ} {P Q : MvPolynomial σ ℂ}
theorem bounded_mv_polynomial_norm.product_powers (m : σ →₀ ℕ) {c : ℂ} (h : ‖c‖ ≤ A) : bounded_mv_polynomial_norm A (monomial m c) := ⟨Unit, inferInstance, fun _ => m, fun _ => c, by simp, by simpa using h⟩
theorem bounded_mv_polynomial_norm.add (p : bounded_mv_polynomial_norm A P) (q : bounded_mv_polynomial_norm B Q) : bounded_mv_polynomial_norm (A + B) (P + Q) := by
  obtain ⟨ι, _, m, c, rfl, h⟩ := p
  obtain ⟨κ, _, m', c', rfl, h'⟩ := q
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim m m', Sum.elim c c', by simp, by simpa using add_le_add h h'⟩
theorem bounded_mv_polynomial_norm.mul (p : bounded_mv_polynomial_norm A P) (q : bounded_mv_polynomial_norm B Q) : bounded_mv_polynomial_norm (A * B) (P * Q) := by
  obtain ⟨ι, _, m, c, rfl, h⟩ := p
  obtain ⟨κ, _, m', c', rfl, h'⟩ := q
  refine ⟨ι × κ, inferInstance, fun z => m z.1 + m' z.2, fun z => c z.1 * c' z.2, by simp only [Finset.sum_mul_sum, monomial_mul_monomial, Fintype.sum_prod_type], ?_⟩
  simp only [norm_mul, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  exact mul_le_mul h h' (by positivity) (le_trans (by positivity) h)
theorem bounded_mv_polynomial_norm.pow (p : bounded_mv_polynomial_norm A P) (n : ℕ) : bounded_mv_polynomial_norm (A ^ n) (P ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .product_powers 0 norm_one.le
  | succ n i => rw [pow_succ, pow_succ]; exact i.mul p
theorem bounded_mv_polynomial_norm.G_sum {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℂ} (h : ∀ i ∈ s, bounded_mv_polynomial_norm A (f i)) : bounded_mv_polynomial_norm (s.card * A) (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using bounded_mv_polynomial_norm.product_powers (A := 0) (0 : σ →₀ ℕ) (c := 0) (by simp)
  | cons a s n i =>
    rw [Finset.sum_cons, Finset.card_cons, Nat.cast_succ, add_mul, one_mul, add_comm _ A]
    exact (h a (Finset.mem_cons_self a s)).add (i fun j m => h j (Finset.mem_cons_of_mem m))
theorem bounded_mv_polynomial_norm.prod_2 {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℂ} (e : ι → ℕ) (h : ∀ i, bounded_mv_polynomial_norm A (f i)) : bounded_mv_polynomial_norm (A ^ ∑ i ∈ s, e i) (∏ i ∈ s, f i ^ e i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using bounded_mv_polynomial_norm.product_powers (A := 1) (0 : σ →₀ ℕ) (c := 1) (by simp)
  | cons a s n i => rw [Finset.sum_cons, Finset.prod_cons, pow_add]; exact ((h a).pow _).mul i
theorem bounded_mv_polynomial_norm.le (p : bounded_mv_polynomial_norm A P) (α : σ →₀ ℕ) : ‖P.coeff α‖ ≤ A := by
  classical
  obtain ⟨ι, _, m, c, rfl, h⟩ := p
  rw [coeff_sum]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans h
  rw [coeff_monomial]
  split_ifs
  · rfl
  · simp
theorem card (s N d : ℕ) : (column_degree_d_exponent_finset s N d).card ≤ (d + 1) ^ ((s + 1) * N) := by
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : tree_node_tree_pullback_submodule s N => Finset.range (d + 1)) (fun (α : tree_node_tree_pullback_submodule s N →₀ ℕ) q => α q) (fun α m => ?_) fun _ _ _ _ h => Finsupp.ext (congrFun h)).trans (by simp)
  refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun q => Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
  rw [← (Finset.mem_filter.1 m).2 q.1]
  exact Finset.single_le_sum (f := fun i => α (q.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2)
theorem sub_2 {s N d : ℕ} {F : approximate_eigen_valuation s N ℂ} (m : support_bounded_by_degree_ideal_saturation_main_theorems d F) {g : Matrix (Fin N) (Fin N) ℂ} {H : ℝ} (H0 : 0 ≤ H) (hF : ∀ α, ‖F.coeff α‖ ≤ H) (hg : ∀ i j, ‖g i j‖ ≤ H) (α) :
    ‖(matrix_substitution_polynomial g F).coeff α‖ ≤ ((d + 1) ^ ((s + 1) * N) * N ^ ((s + 1) * d) : ℕ) * H ^ ((s + 1) * d + 1) := by
  have l : ∀ q : tree_node_tree_pullback_submodule s N, bounded_mv_polynomial_norm (N * H) (∑ j, C (g q.2 j) * X (q.1, j) : approximate_eigen_valuation s N ℂ) := fun q => by
    simpa using bounded_mv_polynomial_norm.G_sum Finset.univ (f := fun j => (C (g q.2 j) * X (q.1, j) : approximate_eigen_valuation s N ℂ)) fun j _ => by rw [C_mul_X_eq_monomial]; exact .product_powers _ (hg _ _)
  rw [matrix_substitution_polynomial, aeval_def, eval₂_eq']
  refine ((bounded_mv_polynomial_norm.G_sum F.support (A := H * (N * H) ^ ((s + 1) * d)) fun β u => (bounded_mv_polynomial_norm.product_powers 0 (hF β)).mul ?_).le α).trans ?_
  · rw [← (Finset.mem_finsuppAntidiag.1 (Finset.mem_filter.1 (m u)).1).1]
    exact bounded_mv_polynomial_norm.prod_2 _ _ l
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_le_card m).trans (card s N d))) (by positivity)).trans (le_of_eq ?_)
    push_cast
    ring
theorem fiber_card {K : Type} [Field K] (N d : ℕ) (T : Finset K) (z : 0 ∈ T) : ∃ S : Finset (Ideal (exponential_map_posdef N K)), S.card ≤ T.card ^ ((d + 1) ^ N) ^ 2 ∧
    ∀ G : Set (exponential_map_posdef N K), (∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, f.coeff α ∈ T) → Ideal.span G ∈ S := by
  classical
  let t : (Fin N → Fin (d + 1)) → Fin N →₀ ℕ := fun e => Finsupp.equivFunOnFinite.symm fun i => e i
  have sc_inv_lam_pow_c : Function.Injective t := fun e e' h => _root_.funext fun i => Fin.ext (DFunLike.congr_fun h i)
  let L := Fintype.linearCombination K fun e => (monomial (t e) 1 : exponential_map_posdef N K)
  have rep : ∀ g : exponential_map_posdef N K, g.IsHomogeneous d → L (fun e => g.coeff (t e)) = g := fun g h => by
    rw [Fintype.linearCombination_apply]
    simp only [smul_monomial, smul_eq_mul, mul_one]
    rw [← Finset.sum_image (f := fun α => monomial α (g.coeff α)) sc_inv_lam_pow_c.injOn]
    refine (g.as_sum.trans (Finset.sum_subset (fun α u => ?_) fun α _ n => ?_)).symm
    · have q : ∀ i, α i < d + 1 := fun i => Nat.lt_succ_of_le ((monomial_le_degreeOf i u).trans ((degreeOf_le_totalDegree g i).trans h.totalDegree_le))
      exact Finset.mem_image.2 ⟨fun i => Fin.mk (α i) (q i), Finset.mem_univ _, Finsupp.ext fun _ => by simp [t]⟩
    · rw [notMem_support_iff.1 n, map_zero]
  refine ⟨(Fintype.piFinset fun _ : Fin N → Fin (d + 1) => Fintype.piFinset fun _ : Fin N → Fin (d + 1) => T).image fun y => Ideal.span (Set.range fun i => L (y i)),
    Finset.card_image_le.trans (by simp [← pow_mul, pow_two]), fun G h => ?_⟩
  obtain ⟨b, pointwise_subset_of_family_eq, sp, li⟩ := exists_linearIndependent K {y | L y ∈ G ∧ ∀ e, y e ∈ T}
  obtain ⟨j⟩ := (Cardinal.le_def _ _).1 (li.cardinal_le_rank.trans (rank_fun'.trans (Cardinal.mk_fintype (Fin N → Fin (d + 1))).symm).le)
  have c : ∀ i, Function.extend j Subtype.val 0 i ∈ b ∨ Function.extend j Subtype.val 0 i = (0 : (Fin N → Fin (d + 1)) → K) := fun i => by
    by_cases u : ∃ a, j a = i
    · obtain ⟨a, rfl⟩ := u
      rw [j.injective.extend_apply]
      exact .inl a.2
    · exact .inr (Function.extend_apply' _ _ _ u)
  refine Finset.mem_image.2 ⟨Function.extend j Subtype.val 0, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun e => ?_,
    le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)) (Ideal.span_le.2 fun g u => ?_)⟩
  · rcases c i with q | q
    · exact (pointwise_subset_of_family_eq q).2 e
    · rw [q]; exact z
  · rcases c i with q | q
    · exact Ideal.subset_span (pointwise_subset_of_family_eq q).1
    · rw [q, map_zero]; exact zero_mem _
  · rw [← rep g (h g u).1]
    exact (Submodule.span_le (p := ((Ideal.span (Set.range fun i => L (Function.extend j Subtype.val 0 i))).restrictScalars K).comap L)).2
      (fun a m => Ideal.subset_span ⟨j ⟨a, m⟩, congrArg L (j.injective.extend_apply _ _ _)⟩) (sp.ge (Submodule.subset_span ⟨(rep g (h g u).1).symm ▸ u, fun e => (h g u).2 _⟩))
end
end ideal_saturation_main_theorems.E.coefficient_bound_arithmetic_2
