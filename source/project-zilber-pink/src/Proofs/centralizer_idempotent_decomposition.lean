import Proofs.idempotent_trace_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {K : Type} [Field K] {A : Subalgebra K (Matrix ι ι K)}
def is_idempotent_adjoint_compatible (A : Subalgebra K (Matrix ι ι K)) : Subalgebra K (Matrix ι ι K) := A ⊓ Subalgebra.centralizer K (A : Set (Matrix ι ι K))
theorem idempotent_trace_determinant {e : Matrix ι ι K} (h : e * e = e) : ∃ d : ℕ, e.trace = d ∧ ∀ c : K, (c • e + (1 - e)).det = c ^ d := by
  have p : LinearMap.IsProj (LinearMap.range e.toLin') e.toLin' :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  refine ⟨_, by rw [← p.trace, trace_toLin'_eq], fun c => ?_⟩
  have : (c • e + (1 - e)).toLin' = (Submodule.prodEquivOfIsCompl _ _ p.isCompl).conj ((c • LinearMap.id).prodMap LinearMap.id) := by
    rw [map_add, map_sub, map_smul, toLin'_one, ← (Submodule.prodEquivOfIsCompl _ _ p.isCompl).conj_id]
    refine (congrArg (fun f => c • f + (_ - f)) p.eq_conj_prodMap).trans ?_
    rw [← map_smul, ← map_sub, ← map_add]
    congr 1; ext <;> simp
  rw [← LinearMap.det_toLin', this, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap]
  simp
def matrix_mv_polynomial_entries (A : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) : Prop :=
  e ∈ is_idempotent_adjoint_compatible A ∧ e * e = e ∧ e ≠ 0 ∧ ∀ f ∈ is_idempotent_adjoint_compatible A, f * f = f → f * e = 0 ∨ f * e = e
theorem P_idempotent [CharZero K] (k : ℕ) : ∀ e ∈ is_idempotent_adjoint_compatible A, e * e = e → e ≠ 0 → e.trace = k → ∃ (Λ : Type) (_ : Fintype Λ)
    (ε : Λ → Matrix ι ι K), Fintype.card Λ ≤ k ∧ ∑ i, ε i = e ∧ (∀ i, matrix_mv_polynomial_entries A (ε i) ∧ ε i * e = ε i) ∧
      Pairwise fun i j => ε i * ε j = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro e e1 e2 e0 g_inverse_lipschitz
  by_cases p : matrix_mv_polynomial_entries A e
  · obtain ⟨a, a0, -, a1⟩ := idempotent_matrix_trace_is_rank e2 e0
    exact ⟨Unit, inferInstance, fun _ => e, by rwa [← Nat.cast_injective (a1.symm.trans g_inverse_lipschitz)], by simp, fun _ => ⟨p, e2⟩,
      Subsingleton.pairwise⟩
  simp only [matrix_mv_polynomial_entries, e1, e2, true_and, not_and, not_forall, not_or] at p
  obtain ⟨f, f1, f2, l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := p e0
  have c := e1.2 f f1.1
  have g1 : f * e * (f * e) = f * e := by linear_combination (norm := noncomm_ring) f2 * e * e + f * e2 - f * c * e
  have eta2_over_eta3_cubed : f * e * e = f * e := by rw [mul_assoc, e2]
  have m := mul_mem f1 e1
  generalize f * e = u at *
  have analytic_zeta_polynomial_dependence_result : e * u = u := (m.2 e e1.1).trans eta2_over_eta3_cubed
  have g2 : (e - u) * (e - u) = e - u := by linear_combination (norm := noncomm_ring) e2 + g1 - eta2_over_eta3_cubed - analytic_zeta_polynomial_dependence_result
  obtain ⟨a, a0, -, a1⟩ := idempotent_matrix_trace_is_rank g1 l_fixes_vector_c
  obtain ⟨b, index_three, -, bound_iterated⟩ := idempotent_matrix_trace_is_rank g2 (sub_ne_zero.2 (Ne.symm bracket_mul_vec_commute_phi))
  obtain rfl : k = a + b := Nat.cast_injective (R := K) (by rw [Nat.cast_add, ← g_inverse_lipschitz, ← a1, ← bound_iterated, trace_sub, add_sub_cancel])
  obtain ⟨Λ, _, ε, h1, h2, h3, h4⟩ := ih a (by omega) u m g1 l_fixes_vector_c a1
  obtain ⟨Λ', _, ε', matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := ih b (by omega) _ (sub_mem e1 m) g2 (sub_ne_zero.2 (Ne.symm bracket_mul_vec_commute_phi)) bound_iterated
  have o : ∀ i j, ε i * ε' j = 0 := fun i j => by
    rw [← (h3 i).2, ← (unit_shift_lemma j).2, ← (unit_shift_lemma j).1.1.2 _ (sub_mem e1 m).1, mul_assoc, ← mul_assoc u, mul_sub, eta2_over_eta3_cubed, g1]; simp
  refine ⟨Λ ⊕ Λ', inferInstance, Sum.elim ε ε', by rw [Fintype.card_sum]; omega, by simp [h2, matrix_left_inverse], ?_, ?_⟩
  · rintro (i | i)
    · exact ⟨(h3 i).1, show ε i * e = ε i by rw [← (h3 i).2, mul_assoc, eta2_over_eta3_cubed]⟩
    · exact ⟨(unit_shift_lemma i).1, show ε' i * e = ε' i by rw [← (unit_shift_lemma i).2, mul_assoc, sub_mul, eta2_over_eta3_cubed, e2]⟩
  · rintro (i | i) (j | j) n
    exacts [h4 fun z => n (congrArg _ z), o i j, ((h3 j).1.1.2 _ (unit_shift_lemma i).1.1.1).trans (o j i), pair_four_eq_neg_2 fun z => n (congrArg _ z)]
variable {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι K} (d : dual_basis_pair_for_submodule A.toSubmodule b b') {e : Matrix ι ι K} (p : matrix_mv_polynomial_entries A e)
include d p
theorem matrix_mv_polynomial_entries.action_preserves_membership {x : Matrix ι ι K} (m : x ∈ is_idempotent_adjoint_compatible A) (n : x * e ≠ 0) : ∃ y ∈ is_idempotent_adjoint_compatible A, y * x = e := by
  obtain ⟨f, y, f1, one_le_y_x, -, f2, l_fixes_vector_c, y2⟩ := d.nilpotent_vector_in_span m.1 m.2
  refine ⟨e * y, mul_mem p.1 one_le_y_x, ?_⟩
  rw [mul_assoc, y2, mul_sub, f1.2 e p.1.1, (p.2.2.2 f f1 f2).resolve_right fun z => n (by
    rw [← z, ← mul_assoc, l_fixes_vector_c, zero_mul]), mul_one, sub_zero]
theorem matrix_mv_polynomial_entries.ker_2 [CharZero K] {x y : Matrix ι ι K} (m : x ∈ A) (x1 : x * e = x) (one_le_y_x : e * y = y) (h : ∀ a ∈ A, x * a * y = 0) :
    x = 0 ∨ y = 0 := by
  obtain ⟨w, w_of_EE_identity, -, W_cubed_zero⟩ := d.gamma_in_level3_implies
  refine or_iff_not_imp_right.2 fun n => d.Q_to_B m fun a k => ?_
  have c : ∑ j, b j * (w * a * x) * b' j ∈ is_idempotent_adjoint_compatible A :=
    ⟨sum_mem fun j _ => mul_mem (mul_mem (d.m' j).1 (mul_mem (mul_mem w_of_EE_identity k) m)) (d.m' j).2, fun _ k => d.exists_commute k _⟩
  have := d.main_convergence_proved (w * a * x) e p.1.2
  have z0 : (∑ j, b j * (w * a * x) * b' j) * e = 0 := by_contra fun z => n (by
    obtain ⟨u, -, k⟩ := p.action_preserves_membership d c z
    rw [← one_le_y_x, ← k, mul_assoc, Finset.sum_mul]
    simp only [mul_assoc, ← mul_assoc x, h _ (d.m' _).2, mul_zero, Finset.sum_const_zero])
  rw [z0, trace_zero, ← mul_assoc, mul_assoc _ x, x1, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 W_cubed_zero, one_mul, trace_mul_comm] at this
  exact this.symm
end
variable {l : ℕ} [Fact l.Prime] {x y n n' e : Matrix ι ι ℚ_[l]}
abbrev p_adic_integer_matrix_subring (l : ℕ) [Fact l.Prime] : Subring (Matrix ι ι ℚ_[l]) := (PadicInt.subring l).matrix
def span_inclusion (a : ℤ) (x : Matrix ι ι ℚ_[l]) : Prop := (l : ℚ_[l]) ^ a • x ∈ p_adic_integer_matrix_subring l
theorem p_adic_prime_nonzero : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem eval_grid_pair {a : ℤ} {c : ℚ_[l]} (h : c ≠ 0) : (l : ℚ_[l]) ^ a * c ∈ PadicInt.subring l ↔ 0 ≤ a + c.valuation := by
  rw [PadicInt.mem_subring_iff, Padic.norm_le_one_iff_val_nonneg, Padic.valuation_mul (zpow_ne_zero _ p_adic_prime_nonzero) h,
    Padic.valuation_zpow, Padic.valuation_p, mul_one]
theorem matrix_integral_entrywise_valuation {a : ℤ} : span_inclusion a x ↔ ∀ i j, x i j ≠ 0 → 0 ≤ a + (x i j).valuation := forall₂_congr fun i j =>
  ⟨fun h n => (eval_grid_pair n).1 h, fun h => (em (x i j = 0)).elim (fun z => by simp [z]) fun n => (eval_grid_pair n).2 (h n)⟩
theorem span_monotone_in_bound {a b : ℤ} (h : span_inclusion a x) (k : a ≤ b) : span_inclusion b x := matrix_integral_entrywise_valuation.2 fun i j n => by have := matrix_integral_entrywise_valuation.1 h i j n; omega
theorem matrix_integral_at_zero_level : span_inclusion 0 x ↔ x ∈ p_adic_integer_matrix_subring l := by rw [span_inclusion, _root_.zpow_zero, one_smul]
theorem valuation_scalar_mul_iff {a b : ℤ} : span_inclusion a ((l : ℚ_[l]) ^ b • x) ↔ span_inclusion (a + b) x := by rw [span_inclusion, span_inclusion, smul_smul, zpow_add₀ p_adic_prime_nonzero]
theorem valuation_mul_add_integer_matrix_properties {a b : ℤ} (h : span_inclusion a x) (k : span_inclusion b y) : span_inclusion (a + b) (x * y) := by
  have := mul_mem h k; rwa [smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add₀ p_adic_prime_nonzero] at this
theorem valuation_add_integer_matrix_properties {a : ℤ} (h : span_inclusion a x) (k : span_inclusion a y) : span_inclusion a (x + y) := by rw [span_inclusion, smul_add]; exact add_mem h k
theorem valuation_bounded_exists (x : Matrix ι ι ℚ_[l]) : ∃ a : ℕ, span_inclusion a x := by
  obtain ⟨a, h⟩ := (Set.finite_range fun p : ι × ι => (x p.1 p.2).valuation.natAbs).bddAbove
  exact ⟨a, matrix_integral_entrywise_valuation.2 fun i j _ => by have : (x i j).valuation.natAbs ≤ a := h ⟨(i, j), rfl⟩; omega⟩
theorem valuation_minimal_exists (h : x ≠ 0) : ∃ a, span_inclusion a x ∧ ¬span_inclusion (a - 1) x := by
  obtain ⟨i, k⟩ := Function.ne_iff.1 h
  obtain ⟨j, k⟩ := Function.ne_iff.1 k
  obtain ⟨a, b, c⟩ := Int.exists_least_of_bdd (P := fun a => span_inclusion a x) ⟨-(x i j).valuation, fun a z => by
    have := matrix_integral_entrywise_valuation.1 z i j k; omega⟩ ((valuation_bounded_exists x).elim fun a z => ⟨a, z⟩)
  exact ⟨a, b, fun z => by have := c _ z; omega⟩
theorem valuation_set_is_clopen (a : ℤ) : IsClopen {x : Matrix ι ι ℚ_[l] | span_inclusion a x} := by
  have : {x : Matrix ι ι ℚ_[l] | span_inclusion a x} = ⋂ i, ⋂ j, (fun x => (l : ℚ_[l]) ^ a * x i j) ⁻¹' Metric.closedBall 0 1 := by
    ext x; simp only [Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff]; rfl
  rw [this]
  exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).preimage (by fun_prop)
theorem valuation_det_bound_integer_matrix_properties {a : ℤ} (h : span_inclusion a x) (n : x.det ≠ 0) : 0 ≤ a * Fintype.card ι + x.det.valuation := by
  rw [← eval_grid_pair n, _root_.zpow_mul, _root_.zpow_natCast, ← det_smul, det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
def rho_structure (x : Matrix ι ι ℚ_[l]) : Prop := ∃ s : ℕ, ∀ k, span_inclusion s (x ^ k)
def relative_valuation (e n : Matrix ι ι ℚ_[l]) : ℤ := (n * e + (1 - e)).det.valuation
variable {A : Subalgebra ℚ_[l] (Matrix ι ι ℚ_[l])} (p : matrix_mv_polynomial_entries A e)
section
include p
theorem scalar_mul_preserves_rho_H (m : y ∈ A) : x * y * e + (1 - e) = (x * e + (1 - e)) * (y * e + (1 - e)) := by
  linear_combination (norm := noncomm_ring) (x - 1) * p.1.2 y m * e + (x - 1 - x * y + y) * p.2.1
theorem h_alpha_nonzero (m : y ∈ A) (h : x * y * e = e) : (x * e + (1 - e)).det ≠ 0 ∧ (y * e + (1 - e)).det ≠ 0 := by
  rw [← mul_ne_zero_iff, ← det_mul, ← scalar_mul_preserves_rho_H p m, h]; simp
theorem cayley_transform_additive (m : y ∈ A) (a : (x * e + (1 - e)).det ≠ 0) (b : (y * e + (1 - e)).det ≠ 0) :
    relative_valuation e (x * y) = relative_valuation e x + relative_valuation e y := by rw [relative_valuation, scalar_mul_preserves_rho_H p m, det_mul, Padic.valuation_mul a b]; rfl
theorem relative_valuation_sum_zero (m : y ∈ A) (h : x * y * e = e) : relative_valuation e x + relative_valuation e y = 0 := by
  rw [← cayley_transform_additive p m (h_alpha_nonzero p m h).1 (h_alpha_nonzero p m h).2, relative_valuation, h]; simp
theorem trace_degree_formula : ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card ι ∧ e.trace = d ∧ ∀ (a : ℤ), ∀ y ∈ A, (y * e + (1 - e)).det ≠ 0 →
    ((l : ℚ_[l]) ^ a • y * e + (1 - e)).det ≠ 0 ∧ relative_valuation e ((l : ℚ_[l]) ^ a • y) = a * d + relative_valuation e y := by
  obtain ⟨d, d1, d2⟩ := idempotent_trace_determinant p.2.1
  obtain ⟨c, c0, c1, c2⟩ := idempotent_matrix_trace_is_rank p.2.1 p.2.2.1
  obtain rfl : c = d := Nat.cast_injective (c2.symm.trans d1)
  refine ⟨c, c0, c1, c2, fun a y m n => ?_⟩
  have z := pow_ne_zero c (zpow_ne_zero a (p_adic_prime_nonzero (l := l)))
  rw [relative_valuation, ← smul_one_mul _ y, scalar_mul_preserves_rho_H p m, det_mul, smul_one_mul, d2, Padic.valuation_mul z n, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p, mul_one, mul_comm a]
  exact ⟨mul_ne_zero z n, rfl⟩
theorem power_bounded_relative_valuation_nonneg (m : x ∈ A) (a : (x * e + (1 - e)).det ≠ 0) (h : rho_structure x) : 0 ≤ relative_valuation e x := by
  obtain ⟨s, h⟩ := h
  obtain ⟨t, t1⟩ := valuation_bounded_exists e
  obtain ⟨u, u1⟩ := valuation_bounded_exists (1 - e)
  have k : ∀ k, x ^ k * e + (1 - e) = (x * e + (1 - e)) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, scalar_mul_preserves_rho_H p m, ih]
  have := valuation_det_bound_integer_matrix_properties (a := (s + t + u : ℕ)) (valuation_add_integer_matrix_properties (span_monotone_in_bound (valuation_mul_add_integer_matrix_properties (h ((s + t + u) * Fintype.card ι + 1)) t1) (by omega))
    (span_monotone_in_bound u1 (by omega))) (by rw [k, det_pow]; exact pow_ne_zero _ a)
  rw [k, det_pow, Padic.valuation_pow, ← Nat.cast_mul] at this
  generalize (s + t + u) * Fintype.card ι = j at this
  by_contra! c
  rw [relative_valuation] at c
  push_cast at this; nlinarith
theorem log_ratio_bounded {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ_[l]} (d : dual_basis_pair_for_submodule A.toSubmodule b b') {O : Set (Matrix ι ι ℚ_[l])}
    (o : A.toSubmodule = Submodule.span ℚ_[l] O) (s₀ : ℕ) : ∃ s : ℕ, ∀ n ∈ A, ∀ n' ∈ A, n * n' = 1 →
      (∀ a ∈ O, span_inclusion s₀ (n * a * n')) →
      0 ≤ relative_valuation e n → span_inclusion s (n * e) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ({x | span_inclusion 0 x} \ {x | span_inclusion (-1) x}) ∩ ((A.toSubmodule : Set _) ∩ {x | x * e = x}) := ⟨_, rfl⟩
  have c : IsCompact S := (isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι =>
    isCompact_closedBall (0 : ℚ_[l]) 1).of_isClosed_subset (hS ▸ ((valuation_set_is_clopen 0).diff (valuation_set_is_clopen _)).isClosed.inter
      (A.toSubmodule.closed_of_finiteDimensional.inter (isClosed_eq (by fun_prop) continuous_id)))
    fun x h i _ j _ => mem_closedBall_zero_iff.2 (matrix_integral_at_zero_level.1 (hS ▸ h).1.1 i j)
  obtain ⟨t, ht⟩ := (c.prod c).elim_directed_cover (fun t : ℕ => ⋃ a ∈ O, (fun q => q.1 * a * q.2) ⁻¹' {x | span_inclusion (-t) x}ᶜ)
    (fun t => isOpen_biUnion fun a _ => (valuation_set_is_clopen _).compl.isOpen.preimage (by fun_prop)) (fun q ⟨h, h'⟩ => by
      rw [hS] at h h'
      obtain ⟨a, m, z⟩ : ∃ a ∈ O, q.1 * a * q.2 ≠ 0 := by
        by_contra! z
        refine (p.ker_2 d h.2.1 h.2.2 ((p.1.2 _ h'.2.1).symm.trans h'.2.2) fun a m => Submodule.span_le (p := LinearMap.ker
          (LinearMap.mulRight _ q.2 ∘ₗ LinearMap.mulLeft _ q.1)).2 z (o.le m)).elim (fun k => h.1.2 ?_) fun k => h'.1.2 ?_ <;>
          simp [k, span_inclusion]
      obtain ⟨t, -, k⟩ := valuation_minimal_exists z
      exact Set.mem_iUnion.2 ⟨(t - 1).natAbs, Set.mem_biUnion m fun u => k (span_monotone_in_bound u (by omega))⟩)
    (Monotone.directed_le fun s t h => Set.iUnion₂_mono fun a _ q k u => k (span_monotone_in_bound u (by omega)))
  obtain ⟨s, s1⟩ := valuation_bounded_exists e
  obtain ⟨u, u1⟩ := valuation_bounded_exists (1 - e)
  obtain ⟨r, height_zero_real, -, -, r1⟩ := trace_degree_formula p
  have k : ∀ n ∈ A, ∀ n', n' * n = 1 → ∃ a : ℤ, (l : ℚ_[l]) ^ a • n * e ∈ S := fun n m n' h => by
    obtain ⟨a, a1, a2⟩ := valuation_minimal_exists (x := n * e) fun z => p.2.2.1 (by rw [← one_mul e, ← h, mul_assoc, z, mul_zero])
    refine ⟨a, hS ▸ ⟨?_, A.mul_mem (A.smul_mem m _) p.1.1, (mul_assoc _ _ _).trans (congrArg _ p.2.1)⟩⟩
    rw [smul_mul_assoc]
    exact ⟨matrix_integral_at_zero_level.2 a1, fun z => a2 (by simpa only [neg_add_eq_sub] using valuation_scalar_mul_iff.1 z)⟩
  refine ⟨t + (s₀ + s) + u * Fintype.card ι, fun n m n' m' h i v => ?_⟩
  obtain ⟨a, a1⟩ := k n m n' (mul_eq_one_comm.1 h)
  obtain ⟨a', a2⟩ := k n' m' n h
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := Set.mem_iUnion₂.1 (ht (Set.mk_mem_prod a1 a2))
  rw [hS] at a1 a2
  have h' : n * n' * e = e := by rw [h, one_mul]
  have f := valuation_det_bound_integer_matrix_properties (valuation_add_integer_matrix_properties (span_monotone_in_bound a2.1.1 (by omega)) u1) (r1 a' n' m' (h_alpha_nonzero p m' h').2).1
  rw [← relative_valuation, (r1 a' n' m' (h_alpha_nonzero p m' h').2).2] at f
  have g := relative_valuation_sum_zero p m' h'
  have : a + a' - t < s₀ + s := by_contra fun z => w_of_WEx_identity (by
    have : (l : ℚ_[l]) ^ a • n * e * w * ((l : ℚ_[l]) ^ a' • n' * e) = (l : ℚ_[l]) ^ a' • (l : ℚ_[l]) ^ a • (n * w * n' * e) := by
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [mul_assoc n e, ← p.1.2 w (o.ge (Submodule.subset_span w_of_EE_identity)), p.1.2 n' m', mul_assoc (n * w), p.1.2 n' m']
      simp only [mul_assoc, ← mul_assoc e e, p.2.1]
    change span_inclusion _ (_ * w * _)
    rw [this, valuation_scalar_mul_iff, valuation_scalar_mul_iff]
    exact span_monotone_in_bound (valuation_mul_add_integer_matrix_properties (i w w_of_EE_identity) s1) (by omega))
  have q := a1.1.1
  rw [smul_mul_assoc] at q
  refine span_monotone_in_bound (valuation_scalar_mul_iff.1 q) ?_
  have : -(u * Fintype.card ι : ℤ) ≤ a' := by_contra fun z => by
    have : (0 : ℤ) ≤ u * Fintype.card ι := by positivity
    nlinarith [mul_nonneg (show 0 ≤ -a' by linarith) (show (0 : ℤ) ≤ r - 1 by omega)]
  push_cast; omega
end

end almost_complex_lattice_automorphic.integer_matrix_properties
