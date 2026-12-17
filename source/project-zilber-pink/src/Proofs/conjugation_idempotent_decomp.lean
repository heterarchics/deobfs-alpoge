import Proofs.centralizer_idempotent_decomposition
import Proofs.eigenvalue_denominator_bounds
import Proofs.matrix_rat_cast_properties

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integer_matrix_properties
open Matrix Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {K : Type} [Field K] {𝒢 : Set (Matrix ι ι K)} {n n' a a' : Matrix ι ι K}
structure seminorm_structure (𝒢 : Set (Matrix ι ι K)) (n n' : Matrix ι ι K) : Prop where
  m : n ∈ Algebra.adjoin K 𝒢
  m' : n' ∈ Algebra.adjoin K 𝒢
  i : n * n' = 1
  g : ∀ g ∈ 𝒢, n * g * n' ∈ 𝒢 ∧ n' * g * n ∈ 𝒢
theorem seminorm_structure.symm (h : seminorm_structure 𝒢 n n') : seminorm_structure 𝒢 n' n := ⟨h.m', h.m, mul_eq_one_comm.1 h.i, fun g m => (h.g g m).symm⟩
theorem seminorm_structure.mul (h : seminorm_structure 𝒢 n n') (k : seminorm_structure 𝒢 a a') : seminorm_structure 𝒢 (n * a) (a' * n') :=
  ⟨mul_mem h.m k.m, mul_mem k.m' h.m', by rw [mul_assoc, ← mul_assoc a, k.i, one_mul, h.i], fun g m => by
    simpa only [mul_assoc] using And.intro (h.g _ (k.g g m).1).1 (k.g _ (h.g g m).2).2⟩
theorem unit_in_adjoin_is_conjugation_pair (h : a ∈ is_idempotent_adjoint_compatible (Algebra.adjoin K 𝒢)) (h' : a' ∈ Algebra.adjoin K 𝒢) (e : a * a' = 1) : seminorm_structure 𝒢 a a' :=
  ⟨h.1, h', e, fun g m => by
    have := h.2 g (Algebra.subset_adjoin m)
    rw [mul_assoc a', this, ← mul_assoc, mul_eq_one_comm.1 e, ← this, mul_assoc, e, mul_one, one_mul]; exact ⟨m, m⟩⟩
theorem seminorm_structure.definable_x (h : seminorm_structure 𝒢 n n') {o : Matrix ι ι K} (m : o ∈ Submonoid.closure 𝒢) : n * o * n' ∈ Submonoid.closure 𝒢 := by
  induction m using Submonoid.closure_induction with
  | mem g m => exact Submonoid.subset_closure (h.g g m).1
  | one => rw [mul_one, h.i]; exact one_mem _
  | mul x y _ _ a b => simpa only [mul_assoc, ← mul_assoc n' n, h.symm.i, one_mul] using mul_mem a b
structure structure_idempotent_commutation (A : Subalgebra K (Matrix ι ι K)) {Λ : Type} [Fintype Λ] (ε : Λ → Matrix ι ι K) : Prop where
  card : Fintype.card Λ ≤ Fintype.card ι
  sum : ∑ i, ε i = 1
  pm : ∀ i, matrix_mv_polynomial_entries A (ε i)
  weight_equiv_negation : Pairwise fun i j => ε i * ε j = 0
theorem existence_orthogonal_idempotent_decomposition [CharZero K] (A : Subalgebra K (Matrix ι ι K)) : ∃ (Λ : Type) (_ : Fintype Λ) (ε : Λ → Matrix ι ι K), structure_idempotent_commutation A ε := by
  by_cases z : (1 : Matrix ι ι K) = 0
  · exact ⟨Empty, inferInstance, nofun, by simp, by rw [z]; exact Finset.sum_of_isEmpty _, nofun, nofun⟩
  obtain ⟨Λ, _, ε, a, b, c, d⟩ := P_idempotent _ 1 (one_mem (is_idempotent_adjoint_compatible A)) (one_mul 1) z trace_one
  exact ⟨Λ, inferInstance, ε, a, b, fun i => (c i).1, d⟩
end
variable {l : ℕ} [Fact l.Prime] {𝒢 : Set (Matrix ι ι ℚ_[l])} {n n' a a' x y e : Matrix ι ι ℚ_[l]}
theorem seminorm_structure.spectrum_ncard (h : seminorm_structure 𝒢 n n') (p : matrix_mv_polynomial_entries (Algebra.adjoin ℚ_[l] 𝒢) e) : (n * e + (1 - e)).det ≠ 0 :=
  (h_alpha_nonzero p h.m' (by rw [h.i, one_mul])).1
theorem seminorm_structure.nonunit_iff_valuation_lt_one (h : seminorm_structure 𝒢 n n') (k : seminorm_structure 𝒢 a a') (p : matrix_mv_polynomial_entries (Algebra.adjoin ℚ_[l] 𝒢) e) : relative_valuation e (n * a) = relative_valuation e n + relative_valuation e a :=
  cayley_transform_additive p k.m (h.spectrum_ncard p) (k.spectrum_ncard p)
theorem scalar_mul_quotient_rule {c : ℚ_[l]} (h : c ∈ PadicInt.subring l) (m : x ∈ p_adic_integer_matrix_subring l) : c • x ∈ p_adic_integer_matrix_subring l :=
  fun i j => (PadicInt.subring l).mul_mem h (m i j)
def positive_valuation_set (𝒢 : Set (Matrix ι ι ℚ_[l])) : Set (Matrix ι ι ℚ_[l]) := {n | (∃ n', seminorm_structure 𝒢 n n') ∧ rho_structure n}
structure bounded_valuation_data (𝒢 : Set (Matrix ι ι ℚ_[l])) {Λ : Type} [Fintype Λ] (ε : Λ → Matrix ι ι ℚ_[l]) : Prop where
  id : structure_idempotent_commutation (Algebra.adjoin ℚ_[l] 𝒢) ε
  du : ∃ b b' : ι × ι → Matrix ι ι ℚ_[l], dual_basis_pair_for_submodule (Algebra.adjoin ℚ_[l] 𝒢).toSubmodule b b'
  extract_witness_from_existential_bounded_field_degree_framework : ∃ s : ℕ, ∀ o ∈ Submonoid.closure 𝒢, span_inclusion s o
variable {Λ : Type} [Fintype Λ] {ε : Λ → Matrix ι ι ℚ_[l]} (L : bounded_valuation_data 𝒢 ε)
include L
theorem bounded_valuation_data.property_C_monotone : ∃ s : ℕ, ∀ n n', seminorm_structure 𝒢 n n' → (∀ i, 0 ≤ relative_valuation (ε i) n) → span_inclusion s n := by
  obtain ⟨b, b', d⟩ := L.du
  obtain ⟨s₀, o⟩ := L.extract_witness_from_existential_bounded_field_degree_framework
  choose s h using fun i => log_ratio_bounded (L.id.pm i) d (Algebra.adjoin_eq_span _ _) s₀
  refine ⟨∑ i, s i, fun n n' k v => ?_⟩
  rw [span_inclusion, ← mul_one n, ← L.id.sum, Finset.mul_sum, Finset.smul_sum]
  exact sum_mem fun i m => span_monotone_in_bound (h i n k.m n' k.m' k.i (fun a m => o _ (k.definable_x m)) (v i))
    (Int.ofNat_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) m))
theorem bounded_valuation_data.polynomial_nat_bounded_by_power (h : seminorm_structure 𝒢 n n') : rho_structure n ↔ ∀ i, 0 ≤ relative_valuation (ε i) n := by
  refine ⟨fun k i => power_bounded_relative_valuation_nonneg (L.id.pm i) h.m (h.spectrum_ncard (L.id.pm i)) k, fun v => L.property_C_monotone.imp fun s b k => ?_⟩
  suffices H : seminorm_structure 𝒢 (n ^ k) (n' ^ k) ∧ ∀ i, 0 ≤ relative_valuation (ε i) (n ^ k) from b _ _ H.1 H.2
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact ⟨unit_in_adjoin_is_conjugation_pair (one_mem _) (one_mem _) (one_mul 1), fun i => by simp [relative_valuation]⟩
  | succ k ih =>
    rw [pow_succ, pow_succ']
    exact ⟨ih.1.mul h, fun i => by rw [ih.1.nonunit_iff_valuation_lt_one h (L.id.pm i)]; exact add_nonneg (ih.2 i) (v i)⟩
theorem bounded_valuation_data.monomial_two_var : ∃ s : ℕ, ∀ x ∈ Submonoid.closure (𝒢 ∪ positive_valuation_set 𝒢), span_inclusion s x := by
  obtain ⟨s, b⟩ := L.property_C_monotone
  obtain ⟨s₀, o⟩ := L.extract_witness_from_existential_bounded_field_degree_framework
  have n1 : seminorm_structure 𝒢 1 1 ∧ ∀ i, 0 ≤ relative_valuation (ε i) 1 := ⟨unit_in_adjoin_is_conjugation_pair (one_mem _) (one_mem _) (one_mul 1), fun i => by simp [relative_valuation]⟩
  refine ⟨s + s₀, fun x m => ?_⟩
  obtain ⟨n, n', h, w, k, rfl⟩ : ∃ n n', (seminorm_structure 𝒢 n n' ∧ ∀ i, 0 ≤ relative_valuation (ε i) n) ∧ ∃ w ∈ Submonoid.closure 𝒢, x = n * w := by
    induction m using Submonoid.closure_induction with
    | mem g m =>
      obtain m | ⟨⟨n', a⟩, c⟩ := m
      exacts [⟨1, 1, n1, g, Submonoid.subset_closure m, (one_mul g).symm⟩, ⟨g, n', ⟨a, (L.polynomial_nat_bounded_by_power a).1 c⟩, 1, one_mem _, (mul_one g).symm⟩]
    | one => exact ⟨1, 1, n1, 1, one_mem _, (one_mul 1).symm⟩
    | mul x y _ _ a c =>
      obtain ⟨n, n', h, w, k, rfl⟩ := a
      obtain ⟨u, u', h', w', k', rfl⟩ := c
      exact ⟨_, _, ⟨h.1.mul h'.1, fun i => by rw [h.1.nonunit_iff_valuation_lt_one h'.1 (L.id.pm i)]; exact add_nonneg (h.2 i) (h'.2 i)⟩, _,
        mul_mem (h'.1.symm.definable_x k) k', by simp only [mul_assoc, ← mul_assoc u u', h'.1.i, one_mul]⟩
  exact_mod_cast valuation_mul_add_integer_matrix_properties (b n n' h.1 h.2) (o w k)
theorem bounded_valuation_data.zmod_char_group_homomorphism : ∃ f : Matrix ι ι ℚ_[l] → Fin (Fintype.card ι) → Fin (Fintype.card ι + 1), ∀ n n' u u', seminorm_structure 𝒢 n n' → seminorm_structure 𝒢 u u' →
    f n = f u → ∃ a ∈ is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] 𝒢), ∃ k', a * (n * u') * k' = 1 ∧ a * (n * u') ∈ positive_valuation_set 𝒢 ∧ k' ∈ positive_valuation_set 𝒢 := by
  classical
  choose d d0 d1 _ d2 using fun i => trace_degree_formula (L.id.pm i)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (L.id.card.trans_eq (Fintype.card_fin _).symm)
  have r : ∀ i (t : ℤ), 0 ≤ t % d i ∧ t % d i < d i := fun i t =>
    ⟨Int.emod_nonneg _ (by have := d0 i; omega), Int.emod_lt_of_pos _ (by have := d0 i; omega)⟩
  refine ⟨fun n => Function.extend j (fun i => ⟨(relative_valuation (ε i) n % d i).toNat, by have := r i (relative_valuation (ε i) n); have := d1 i; omega⟩) 0,
    fun n n' u u' h k e => ?_⟩
  have w := h.mul k.symm
  have : ∀ i, ∃ t : ℤ, relative_valuation (ε i) (n * u') = d i * t := fun i => by
    have := congrFun e (j i)
    simp only [j.injective.extend_apply, Fin.mk.injEq] at this
    rw [h.nonunit_iff_valuation_lt_one k.symm (L.id.pm i), eq_neg_of_add_eq_zero_right (relative_valuation_sum_zero (L.id.pm i) k.m' (by rw [k.i, one_mul])), ← sub_eq_add_neg]
    exact Int.ModEq.dvd (by have := r i (relative_valuation (ε i) n); have := r i (relative_valuation (ε i) u); unfold Int.ModEq; omega)
  choose t ht using this
  have c : ∀ c : Λ → ℚ_[l], ∑ i, c i • ε i ∈ is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] 𝒢) ∧ ∀ i, (∑ i, c i • ε i) * ε i = c i • ε i := fun c =>
    ⟨sum_mem fun i _ => Subalgebra.smul_mem _ (L.id.pm i).1 _, fun i => by
      rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ n => by rw [smul_mul_assoc, L.id.weight_equiv_negation n, smul_zero]) (by simp),
        smul_mul_assoc, (L.id.pm i).2.1]⟩
  have q := (unit_in_adjoin_is_conjugation_pair (c fun i => l ^ (-t i)).1 (c fun i => l ^ t i).1.1 (by
    rw [Finset.mul_sum, ← L.id.sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm, (c _).2, smul_smul, ← zpow_add₀ p_adic_prime_nonzero, add_neg_cancel, _root_.zpow_zero, one_smul])).mul w
  have z : ∀ i, relative_valuation (ε i) ((∑ i, (l : ℚ_[l]) ^ (-t i) • ε i) * (n * u')) = 0 := fun i => by
    rw [relative_valuation, ← (c _).1.2 _ w.m, mul_assoc, (c _).2, mul_smul_comm, ← smul_mul_assoc, ← relative_valuation, (d2 i _ _ w.m (w.spectrum_ncard (L.id.pm i))).2, ht]
    ring
  exact ⟨_, (c _).1, _, q.i, ⟨⟨_, q⟩, (L.polynomial_nat_bounded_by_power q).2 fun i => (z i).ge⟩, ⟨_, q.symm⟩, (L.polynomial_nat_bounded_by_power q.symm).2 fun i => by
    have := relative_valuation_sum_zero (L.id.pm i) q.m' (by rw [q.i, one_mul])
    rw [z, zero_add] at this; exact this.ge⟩
variable (G : ∀ ⦃x⦄, x ∈ positive_valuation_set 𝒢 → x ∈ p_adic_integer_matrix_subring l)
include G
theorem bounded_valuation_data.shifted_finsupp_construction (i : Λ) (m : x ∈ is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] 𝒢)) (n : (x * ε i + (1 - ε i)).det ≠ 0) (v : 0 ≤ relative_valuation (ε i) x) :
    x * ε i ∈ p_adic_integer_matrix_subring l := by
  obtain ⟨b, b', d⟩ := L.du
  have p := L.id.pm i
  have k : ∀ x ∈ is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] 𝒢), (x * ε i + (1 - ε i)).det ≠ 0 → 0 ≤ relative_valuation (ε i) x → x * ε i + (1 - ε i) ∈ p_adic_integer_matrix_subring l :=
    fun x m n v => by
      have e : (x * ε i + (1 - ε i)) * ε i = x * ε i := by rw [add_mul, sub_mul, mul_assoc, p.2.1, one_mul, sub_self, add_zero]
      obtain ⟨y, one_le_y_x, y2⟩ := p.action_preserves_membership d m fun z => p.2.2.1 (by
        rw [← nonsing_inv_mul_cancel_left _ (ε i) n.isUnit, e, z, mul_zero])
      have o : ∀ x ∈ is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] 𝒢), x * ε i + (1 - ε i) ∈ is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] 𝒢) := fun x m =>
        add_mem (mul_mem m p.1) (sub_mem (one_mem _) p.1)
      have q := (unit_in_adjoin_is_conjugation_pair (o y one_le_y_x) (o x m).1 (by rw [← scalar_mul_preserves_rho_H p m.1, y2, p.2.1, add_sub_cancel])).symm
      refine G ⟨⟨_, q⟩, (L.polynomial_nat_bounded_by_power q).2 fun j => ?_⟩
      by_cases z : i = j
      · rwa [← z, relative_valuation, e]
      · rw [relative_valuation, add_mul, sub_mul, mul_assoc, L.id.weight_equiv_negation z]; simp
  obtain ⟨r, -, -, -, r1⟩ := trace_degree_formula p
  have u : 1 ≤ ‖(1 : ℚ_[l]) - l‖ := by
    have := Padic.nonarchimedean (1 - l : ℚ_[l]) l
    rw [sub_add_cancel, norm_one, le_max_iff] at this
    exact this.resolve_right (not_le.2 Padic.norm_p_lt_one)
  have := scalar_mul_quotient_rule (c := (1 - l)⁻¹) ((norm_inv _).trans_le (inv_le_one_of_one_le₀ u)) (sub_mem (k x m n v)
    (k _ (Subalgebra.smul_mem _ m _) (r1 1 x m.1 n).1 (by rw [(r1 1 x m.1 n).2]; positivity)))
  rwa [add_sub_add_right_eq_sub, _root_.zpow_one, smul_mul_assoc, show x * ε i - (l : ℚ_[l]) • (x * ε i) = (1 - l : ℚ_[l]) • (x * ε i) by
    rw [sub_smul, one_smul], inv_smul_smul₀ (norm_pos_iff.1 (one_pos.trans_le u))] at this
theorem bounded_valuation_data.dual_rep (m : x ∈ is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] 𝒢))
    (h : ∀ y ∈ is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] 𝒢), y ∈ p_adic_integer_matrix_subring l → (y * x).trace ∈ PadicInt.subring l) (s : ℕ)
    (u : s = 1 ∨ ∀ i, (x * ε i + (1 - ε i)).det ≠ 0 → ∃ t : ℤ, relative_valuation (ε i) ((l : ℚ_[l]) ^ t • x) = 0) :
    (((Fintype.card ι).factorial * l ^ s : ℕ) : ℚ_[l]) • x ∈ p_adic_integer_matrix_subring l := by
  obtain ⟨b, b', d⟩ := L.du
  rw [← mul_one x, ← L.id.sum, Finset.mul_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  by_cases z : x * ε i = 0
  · rw [z, smul_zero]; exact zero_mem _
  have p := L.id.pm i
  obtain ⟨y, one_le_y_x, y2⟩ := p.action_preserves_membership d m z
  obtain ⟨r, height_zero_real, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := trace_degree_formula p
  have e : y * x * ε i = ε i := by rw [y2, p.2.1]
  obtain ⟨n1, shift_two⟩ := h_alpha_nonzero p m.1 e
  have v := relative_valuation_sum_zero p m.1 e
  obtain ⟨t, t1, t2⟩ : ∃ t : ℤ, t * r + relative_valuation (ε i) x ≤ 0 ∧ 0 ≤ (t + s) * r + relative_valuation (ε i) x := by
    obtain rfl | u := u
    · have a := Int.ediv_mul_le (-relative_valuation (ε i) x) (show (r : ℤ) ≠ 0 by omega)
      have b := Int.lt_ediv_add_one_mul_self (-relative_valuation (ε i) x) (show (0 : ℤ) < r by omega)
      exact ⟨_, by linarith, by push_cast; linarith⟩
    · obtain ⟨t, a⟩ := u i shift_two
      rw [(minimum_exponential_sum_implies_zero_derivative t x m.1 shift_two).2] at a
      exact ⟨t, a.le, by nlinarith [Int.natCast_nonneg (s * r)]⟩
  have k := h _ (mul_mem (Subalgebra.smul_mem _ one_le_y_x _) p.1) (L.shifted_finsupp_construction G i (Subalgebra.smul_mem _ one_le_y_x _) (minimum_exponential_sum_implies_zero_derivative (-t) y one_le_y_x.1 n1).1
    (by rw [(minimum_exponential_sum_implies_zero_derivative (-t) y one_le_y_x.1 n1).2]; linarith))
  rw [mul_assoc, ← p.1.2 x m.1, smul_mul_assoc, ← mul_assoc, e, trace_smul, r2, smul_eq_mul] at k
  obtain ⟨j, f⟩ := Nat.dvd_factorial height_zero_real r1
  convert scalar_mul_quotient_rule (mul_mem k (natCast_mem _ j)) (L.shifted_finsupp_construction G i (Subalgebra.smul_mem _ m _) (minimum_exponential_sum_implies_zero_derivative (t + s) x m.1 shift_two).1
    ((minimum_exponential_sum_implies_zero_derivative (t + s) x m.1 shift_two).2 ▸ t2)) using 1
  rw [smul_mul_assoc, smul_smul, f, zpow_add₀ p_adic_prime_nonzero, _root_.zpow_neg, _root_.zpow_natCast]
  congr 1; have := zpow_ne_zero t (p_adic_prime_nonzero (l := l)); push_cast; field_simp
theorem bounded_valuation_data.div_p_in_V (P : lie_adjoint_and_bilinear_forms.transcendental_witness l) (i : Λ) (m : x ∈ is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] 𝒢)) (n : (x * ε i + (1 - ε i)).det ≠ 0)
    (h : ∀ a ∈ spectrum ℂ (x.map P.j), a ≠ 0 → ∃ t : ℤ, P.O.valuation a = P.O.valuation (l : ℂ) ^ t) :
    ∃ t : ℤ, relative_valuation (ε i) ((l : ℚ_[l]) ^ t • x) = 0 := by
  obtain ⟨b, b', d⟩ := L.du
  have p := L.id.pm i
  obtain ⟨r, height_zero_real, -, -, minimum_exponential_sum_implies_zero_derivative⟩ := trace_degree_formula p
  let f : Matrix ι ι ℚ_[l] →+* Matrix ι ι ℂ := P.j.mapMatrix
  have sp : ∀ {M : Matrix ι ι ℂ} {a : ℂ} {w}, w ≠ 0 → M *ᵥ w = a • w → a ∈ spectrum ℂ M := fun w_is_grade_zero e => by
    rw [← spectrum_toLin']
    exact (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, w_is_grade_zero⟩).mem_spectrum
  obtain ⟨w, w_is_grade_zero, w_of_EE_identity, w_of_WEx_identity⟩ := common_eigenvector_commuting (Z := f '' is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] 𝒢)) (A := f (ε i)) (a := 1) (by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩; rw [← map_mul, b.2 A a.1, map_mul]) ⟨_, p.1, rfl⟩ (by
      obtain ⟨k, o⟩ : ∃ k, f (ε i) *ᵥ Pi.single k 1 ≠ 0 := by
        by_contra! z
        exact p.2.2.1 (Matrix.map_injective P.j.injective (show f _ = f 0 from ext_of_mulVec_single fun k => by
          rw [z, map_zero, zero_mulVec]))
      exact sp o (by rw [mulVec_mulVec, ← map_mul, p.2.1, one_smul]))
  have smul_linear_map : P.O.valuation (l : ℂ) < 1 := by
    rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
      P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, not_le]
    exact (one_lt_inv₀ (norm_pos_iff.2 p_adic_prime_nonzero)).2 Padic.norm_p_lt_one
  have v0 : P.O.valuation (l : ℂ) ≠ 0 := by simpa using (Fact.out : l.Prime).ne_zero
  have fs : ∀ (t : ℤ) M, f ((l : ℚ_[l]) ^ t • M) = (l : ℂ) ^ t • f M := fun t M => by ext; simp [f]
  have key : ∀ x ∈ is_idempotent_adjoint_compatible (Algebra.adjoin ℚ_[l] 𝒢), (x * ε i + (1 - ε i)).det ≠ 0 → ∀ a : ℂ, f x *ᵥ w = a • w →
      P.O.valuation a = 1 → relative_valuation (ε i) x ≤ 0 := fun x m n a e v => by_contra fun c => by
    have k : ∀ k : ℕ, (x ^ k * ε i + (1 - ε i)).det ≠ 0 ∧ relative_valuation (ε i) (x ^ k) = k * relative_valuation (ε i) x ∧ f (x ^ k) *ᵥ w = a ^ k • w :=
      fun k => by
        induction k with
        | zero => simp [relative_valuation]
        | succ k ih =>
          rw [pow_succ, cayley_transform_additive p m.1 ih.1 n, scalar_mul_preserves_rho_H p m.1, det_mul, map_mul, ← mulVec_mulVec, e, mulVec_smul, ih.2.2, ih.2.1,
            smul_smul, pow_succ']
          exact ⟨mul_ne_zero ih.1 n, by push_cast; ring, rfl⟩
    have g := minimum_exponential_sum_implies_zero_derivative (-1) _ (pow_mem m r).1 (k r).1
    have g := L.shifted_finsupp_construction G i (Subalgebra.smul_mem _ (pow_mem m r) _) g.1 (by rw [g.2, (k r).2.1]; nlinarith)
    have e' : f ((l : ℚ_[l]) ^ (-1 : ℤ) • x ^ r * ε i) *ᵥ w = ((l : ℂ)⁻¹ * a ^ r) • w := by
      rw [map_mul, ← mulVec_mulVec, w_of_EE_identity, one_smul, fs, smul_mulVec, (k r).2.2, smul_smul, _root_.zpow_neg_one]
    obtain ⟨s, s0⟩ := Function.ne_iff.1 w_is_grade_zero
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => P.O.valuation (w j)) ⟨s, Finset.mem_univ _⟩
    have : P.O.valuation ((l : ℂ)⁻¹ * a ^ r * w j) ≤ P.O.valuation (w j) := (congrArg _ (congrFun e' j)).ge.trans
      (P.O.valuation.map_sum_le fun u _ => by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((P.O.valuation_le_one_iff _).2 ((P.int _).2 (g j u)))).trans (hj u (Finset.mem_univ _)))
    rw [map_mul, map_mul, map_pow, v, one_pow, mul_one, map_inv₀, mul_le_iff_le_one_left
      (((Valuation.pos_iff _).2 s0).trans_le (hj s (Finset.mem_univ _))), inv_le_one₀ (zero_lt_iff.2 v0)] at this
    exact this.not_gt smul_linear_map
  obtain ⟨y, one_le_y_x, y2⟩ := p.action_preserves_membership d m fun z => p.2.2.1 (by
    rw [← nonsing_inv_mul_cancel_left _ (ε i) n.isUnit, z, zero_add, sub_mul, p.2.1, one_mul, sub_self, mul_zero])
  obtain ⟨a, idempotent_commutes_with_a⟩ := w_of_WEx_identity _ ⟨x, m, rfl⟩
  obtain ⟨c, e_map_i_idempotent⟩ := w_of_WEx_identity _ ⟨y, one_le_y_x, rfl⟩
  have ac : a * c = 1 := smul_left_injective ℂ w_is_grade_zero (by
    change _ • w = _ • w; rw [← w_of_EE_identity, ← y2, map_mul, ← mulVec_mulVec, idempotent_commutes_with_a, mulVec_smul, e_map_i_idempotent, smul_smul])
  obtain ⟨t, ht⟩ := h a (sp w_is_grade_zero idempotent_commutes_with_a) (left_ne_zero_of_mul_eq_one ac)
  have e : y * x * ε i = ε i := by rw [y2, p.2.1]
  have q_bracket_bound := minimum_exponential_sum_implies_zero_derivative (-t) x m.1 n
  have pm_identity := minimum_exponential_sum_implies_zero_derivative t y one_le_y_x.1 (h_alpha_nonzero p m.1 e).1
  have matrix_right_inverse := key _ (Subalgebra.smul_mem _ m _) q_bracket_bound.1 _ (by rw [fs, smul_mulVec, idempotent_commutes_with_a, smul_smul])
    (by rw [map_mul, map_zpow₀, ht, ← zpow_add₀ v0, neg_add_cancel, _root_.zpow_zero])
  have matrix_left_inverse := key _ (Subalgebra.smul_mem _ one_le_y_x _) pm_identity.1 _ (by rw [fs, smul_mulVec, e_map_i_idempotent, smul_smul])
    (by rw [map_mul, map_zpow₀, ← ht, ← map_mul, ac, map_one])
  exact ⟨-t, by linarith [q_bracket_bound.2, pm_identity.2, relative_valuation_sum_zero p m.1 e]⟩

end almost_complex_lattice_automorphic.integer_matrix_properties
