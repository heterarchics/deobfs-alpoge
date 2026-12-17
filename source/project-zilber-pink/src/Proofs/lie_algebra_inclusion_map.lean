import Proofs.symplectic_form_bilinear
import Proofs.fourier_automorphism_decomp
import Proofs.height_theta_series_approximation
import Proofs.uniform_exponent_bound_2

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open Matrix Complex matrix_quadratic_form_bounds
open matrix_quadratic_form_bounds.number_theoretic_transfer (lie_algebra_basis_structure closure_transfer_across_spans reindexed_product_function unit_factor_of_two complex_exponential_at_rational covering_set_property)
variable {g r M : ℕ}

@[simp] theorem sum_inl_cast_add_left (η : lie_algebra_basis_structure g) (i : Fin g) : p_is_unit (r := r) η (.inl (Fin.castAdd r i)) = η (.inl i) := by simp [p_is_unit, g_inverse_lipschitz]
@[simp] theorem sum_inr_cast_add_right (η : lie_algebra_basis_structure g) (i : Fin g) : p_is_unit (r := r) η (.inr (Fin.castAdd r i)) = η (.inr i) := by simp [p_is_unit, g_inverse_lipschitz]
@[simp] theorem sum_inl_nat_add_zero (η : lie_algebra_basis_structure g) (i : Fin r) : p_is_unit η (.inl (Fin.natAdd g i)) = 0 := by simp [p_is_unit, g_inverse_lipschitz]
@[simp] theorem inclusion_inr_natAdd_zero (η : lie_algebra_basis_structure g) (i : Fin r) : p_is_unit η (.inr (Fin.natAdd g i)) = 0 := by simp [p_is_unit, g_inverse_lipschitz]
theorem castAdd_ne_natAdd_valuation_height_approximation (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun e => by
  have := congrArg Fin.val e
  simp at this; omega
theorem funext_sum_elim {α : Type} {a b : fin_g_coproduct (g + r) → α} (h1 : ∀ i, a (.inl (Fin.castAdd r i)) = b (.inl (Fin.castAdd r i)))
    (h2 : ∀ i, a (.inr (Fin.castAdd r i)) = b (.inr (Fin.castAdd r i)))
    (h3 : ∀ i, a (.inl (Fin.natAdd g i)) = b (.inl (Fin.natAdd g i)))
    (h4 : ∀ i, a (.inr (Fin.natAdd g i)) = b (.inr (Fin.natAdd g i))) : a = b :=
  funext fun i => match i with
    | .inl i => Fin.addCases (motive := fun i => a (.inl i) = b (.inl i)) h1 h3 i
    | .inr i => Fin.addCases (motive := fun i => a (.inr i) = b (.inr i)) h2 h4 i
def inclusion_linear_map (r : ℕ) : lie_algebra_basis_structure g →ₗ[ℤ] lie_algebra_basis_structure (g + r) where
  toFun := p_is_unit
  map_add' a b := funext_sum_elim (by simp) (by simp) (by simp) (by simp)
  map_smul' k a := funext_sum_elim (by simp) (by simp) (by simp) (by simp)
theorem inclusion_additive (a b : lie_algebra_basis_structure g) : p_is_unit (r := r) (a + b) = p_is_unit a + p_is_unit b := (inclusion_linear_map r).map_add a b
theorem inclusion_smul (k : ℤ) (a : lie_algebra_basis_structure g) : p_is_unit (r := r) (k • a) = k • p_is_unit a := (inclusion_linear_map r).map_smul k a
def up (m : Fin r → ℤ) : lie_algebra_basis_structure (g + r) := Sum.elim 0 (Fin.addCases 0 m)
def probability_x (a : lie_algebra_basis_structure (g + r)) : lie_algebra_basis_structure g := a ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem kernel_span_decomposition (a : lie_algebra_basis_structure (g + r)) : a = up (fun j => a (.inr (Fin.natAdd g j))) + p_is_unit (probability_x a) +
    ∑ j, a (.inl (Fin.natAdd g j)) • low ℤ g j :=
  funext_sum_elim (by simp [up, probability_x, low, Pi.single_apply, castAdd_ne_natAdd_valuation_height_approximation]) (by simp [up, probability_x, low]) (by simp [up, low, Pi.single_apply])
    (by simp [up, low])
theorem up_single_basis (m : Fin r → ℤ) : up (g := g) m = ∑ j, m j • up (Pi.single j 1) :=
  funext_sum_elim (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, Pi.single_apply])
def index_map_apply (o : optional_ordered_pair r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem co_reduction_formula (hM : 0 < M) {L : ℕ} (hL : 0 < L) (c₀ : separating_model_data g M) (T : triplet_structure (g + r)) (o : optional_ordered_pair r) (c : separating_model_data g M) :
    units_map_matrix (M * L) c₀ T ((-(4 * (M * L)) : ℤ) • up (index_map_apply o) + (4 * L : ℤ) • p_is_unit fun i => ((c i : ℕ) : ℤ)) =
      F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T (o, c) := by
  have : (M : ℚ) ≠ 0 := by positivity
  have : (L : ℚ) ≠ 0 := by positivity
  rw [units_map_matrix, F.proportional_entries_from, theta_series_lie_algebra.co.eq_1 M T (o, c)]
  congr 2
  refine funext_sum_elim (fun i => ?_) (fun i => ?_) (fun i => by simp [up]) fun i => ?_
  · simp [up]; field_simp
  · simp [up]; field_simp
  · cases o with
    | none => simp [up, index_map_apply]
    | some p =>
      simp only [up, index_map_apply, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Fin.addCases_right, inclusion_inr_natAdd_zero, Option.elim_some]
      split_ifs
      · simp; field_simp
      · simp
theorem eval_scale_invariant {q : ℕ} (hq : 0 < q) (L : ℕ) (c₀ : separating_model_data g M) (T : triplet_structure (g + r)) (a : lie_algebra_basis_structure (g + r)) :
    units_map_matrix (q * L) c₀ T ((q : ℤ) • a) = units_map_matrix L c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [units_map_matrix, units_map_matrix]; congr 2; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]

theorem mul_preserves_valuation_height_approximation {F : Type} [Field F] {h : ℤ} {ζ : ℤ → F} {u : lie_algebra_basis_structure (g + r) → F} (S : theta_function_transformation_structure h ζ u) {c : F} (c0 : c ≠ 0) :
    theta_function_transformation_structure h ζ fun a => c * u a :=
  ⟨valuation_gauss_sum_transcendence.structure_scale_u S.pure c, fun a => by rw [S.even], fun a n => by rw [S.affine_transform, mul_left_comm],
    fun a j => by rw [S.low, mul_left_comm], fun a b d e y hy => by
      have := congrArg (c ^ 4 * ·) (S.base_case_trivial_2 a b d e y hy)
      simp only [Finset.mul_sum] at this
      refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun i _ => by ring)),
    fun a => (S.nz a).imp fun _ he => mul_ne_zero c0 he⟩

theorem eval_satisfies_valuation_height_approximation (witt_trunc_lift : theta_function_existence_statement) {L : ℕ} (hL : 0 < L) (c₀ : separating_model_data g M) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r)
    (n0 : theta_series_lie_algebra.co M T (none, c₀) ≠ 0) : theta_function_transformation_structure (2 * (L : ℤ)) (complex_exponential_at_rational (2 * L)) (units_map_matrix L c₀ T) := by
  have S := witt_trunc_lift g r (2 * L) (by omega) T hT
  have e : units_map_matrix L c₀ T = fun a => (theta_series_lie_algebra.co M T (none, c₀))⁻¹ * filtration_matroid T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    funext a; rw [units_map_matrix, div_eq_inv_mul]; congr 2; funext i; push_cast; ring
  rw [e]
  exact mul_preserves_valuation_height_approximation S (inv_ne_zero n0)

section
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : lie_algebra_basis_structure (g + r) → F}
theorem shift_multiplicative (S : theta_function_transformation_structure h ζ u) (j : Fin r) (k : ℤ) (a : lie_algebra_basis_structure (g + r)) :
    u (a + k • low ℤ g j) = ζ (k * closure_transfer_across_spans (low ℤ g j) a) * u a := by
  have nat : ∀ (n : ℕ) a, u (a + (n : ℤ) • low ℤ g j) = ζ (n * closure_transfer_across_spans (low ℤ g j) a) * u a := fun n a => by
    induction n with
    | zero => simp [S.pure.z0]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, S.low, ih, ← mul_assoc, ← S.pure.add_bound_bounded_arithmetic_instances_2]
      congr 2; rw [valuation_gauss_sum_transcendence.symplectic_form_add_right_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.symplectic_form_smul_right_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.symplectic_form_self_zero]; ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact nat n a
  · have := nat n (a + -(n : ℤ) • low ℤ g j)
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at this
    rw [this, ← mul_assoc, ← S.pure.add_bound_bounded_arithmetic_instances_2, valuation_gauss_sum_transcendence.symplectic_form_add_right_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.symplectic_form_smul_right_valuation_gauss_sum_transcendence, valuation_gauss_sum_transcendence.symplectic_form_self_zero, mul_zero, add_zero, neg_mul,
      neg_add_cancel, S.pure.z0, one_mul]
theorem low_sum_eq (S : theta_function_transformation_structure h ζ u) (d : ℤ) (k : Fin r → ℤ) (a : lie_algebra_basis_structure (g + r)) :
    ∃ n, u (a + ∑ j, (d * k j) • low ℤ g j) = ζ (d * n) * u a := by
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => exact ⟨0, by simp [S.pure.z0]⟩
  | insert j s hj ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨_, by rw [Finset.sum_insert hj, add_comm (_ • _), ← add_assoc, shift_multiplicative S, hn, ← mul_assoc, ← S.pure.add_bound_bounded_arithmetic_instances_2,
      mul_assoc d, ← mul_add]⟩
end

theorem coeff_lift_derivations_and_valuations (witt_trunc_lift : theta_function_existence_statement) (tr : lie_algebra_padic_definitions) : ∃ e : ℕ, ∀ g r M (c₀ : separating_model_data g M), 4 ∣ M → 0 < M → ∀ T ∈ extended_siegel_domain g r,
    theta_series_lie_algebra.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, units_map_matrix (M * L) c₀ T a ∈ A) →
    (∀ k, complex_exponential_at_rational (2 * (M * L)) k ∈ A ∧ ν (complex_exponential_at_rational (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (fin_g_coproduct g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : lie_algebra_basis_structure (g + r), ∃ m : lie_algebra_basis_structure g, ν (units_map_matrix (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • p_is_unit m)) ≠ 0) →
    (∀ c, ν (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c) ≤ B) →
    (∃ U, is_valid_cover U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c)) → ∀ (a : lie_algebra_basis_structure (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (units_map_matrix (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : lie_algebra_basis_structure g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (units_map_matrix (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • p_is_unit m)) := by
  obtain ⟨e, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), ?_⟩
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB pi_pow_mem_A one_point_measure_def mul three_way_shifted_sum nz bound_monotone_exponent ⟨U, ⟨⟨U₀, beta_representation_prop, derivation_integrality⟩, submonoid_of_integrality⟩, lo⟩ a n hn
  have p_adic_prime_nonzero : 0 < M * L := Nat.mul_pos hM hL
  have S := eval_satisfies_valuation_height_approximation witt_trunc_lift p_adic_prime_nonzero c₀ hT n0
  have co := co_reduction_formula hM hL c₀ T
  generalize units_map_matrix (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have log_4_le_3 : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : lie_algebra_basis_structure (g + r) → Γ := fun a => ν (u a)
  have matrix_int_cast : ∀ {a b k}, u a = complex_exponential_at_rational (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (one_point_measure_def k).1 _ (pi_pow_mem_A b), (one_point_measure_def k).2, one_mul]
  have red : ∀ (a : lie_algebra_basis_structure (g + r)) (m : lie_algebra_basis_structure g), ∃ c : fin_g_coproduct g → Fin 4, φ (a + l • p_is_unit m) = φ (a + l • p_is_unit fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (matrix_int_cast (S.affine_transform _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, inclusion_additive, inclusion_smul]; module
  choose cm preservation using fun a : lie_algebra_basis_structure (g + r) => Finite.exists_max fun c : fin_g_coproduct g → Fin 4 => φ (a + l • p_is_unit fun i => ((c i : ℕ) : ℤ))
  let ψ : lie_algebra_basis_structure (g + r) → Γ := fun a => φ (a + l • p_is_unit fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : lie_algebra_basis_structure (g + r)) (m : lie_algebra_basis_structure g), φ (a + l • p_is_unit m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (preservation a c)
  have weight_le_of_val_zero_le : ∀ a, φ a ≤ ψ a := fun a => by simpa [show p_is_unit (r := r) (0 : lie_algebra_basis_structure g) = 0 from (inclusion_linear_map r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (index_map_apply o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := bound_monotone_exponent (o, fun i => ⟨q * cm ((-(4 * l)) • up (index_map_apply o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [log_4_le_3, mul_smul, ← inclusion_smul, ← log_4_le_3]
    rfl
  have w_is_grade_zero : (-(4 * l)) • up (g := g) (index_map_apply (none : optional_ordered_pair r)) = 0 :=
    funext_sum_elim (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, index_map_apply])
  obtain ⟨-, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := tr _ _ Γ (l • inclusion_linear_map r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have galois_division_valuation : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (pi_pow_mem_A a) (pi_pow_mem_A b)) (pi_pow_mem_A c)) (pi_pow_mem_A d), by
          rw [mul _ (mul_mem (mul_mem (pi_pow_mem_A a) (pi_pow_mem_A b)) (pi_pow_mem_A c)) _ (pi_pow_mem_A d), mul _ (mul_mem (pi_pow_mem_A a) (pi_pow_mem_A b)) _ (pi_pow_mem_A c),
            mul _ (pi_pow_mem_A a) _ (pi_pow_mem_A b)]⟩
      obtain ⟨i, hi⟩ := three_way_shifted_sum _ (galois_division_valuation a b c d).1 _ (fun i => mul_mem (one_point_measure_def _).1 (galois_division_valuation _ _ _ _).1) (S.base_case_trivial_2 a b c d y h)
      rw [(galois_division_valuation _ _ _ _).2, mul _ (one_point_measure_def _).1 _ (galois_division_valuation _ _ _ _).1, (one_point_measure_def _).2, one_mul, (galois_division_valuation _ _ _ _).2, mul_smul] at hi
      exact ⟨unit_factor_of_two i, hi⟩, le, fun a => ⟨_, rfl⟩, w_is_grade_zero ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := beta_representation_prop.2 m
      choose k hk using h
      have := lo _ (derivation_integrality c hc)
      rw [← co, w_is_grade_zero, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • p_is_unit _
      rw [← inclusion_smul, ← inclusion_smul, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have integer_matrix_one : 1 ≤ K * B := one_le_mul hK hB
  have graph_subalgebra : ∀ o, ψ ((-(4 * l)) • up (index_map_apply o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (index_map_apply o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ integer_matrix_one)), by
      obtain ⟨c, hc⟩ := submonoid_of_integrality o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((weight_le_of_val_zero_le _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • p_is_unit _ = _
      rw [inclusion_smul, ← hl']; module⟩
  have e1 : ∀ i : Fin r, index_map_apply (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [index_map_apply, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (index_map_apply (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine funext_sum_elim (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, index_map_apply, a1, h.ne]
    · simp [up, index_map_apply, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := opaque_implication_3 r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ integer_matrix_one)) (fun i => e1 i ▸ graph_subalgebra _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ graph_subalgebra _
      · rw [add_comm]; exact e2 i' i h ▸ graph_subalgebra _) (by simpa [hN'] using hn)
  have eisenstein_e2 : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [up_single_basis fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [eisenstein_e2] at s1 s2
  have sh : ∀ m : lie_algebra_basis_structure g, φ (N • a + l • p_is_unit m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • p_is_unit m) := fun m => by
    obtain ⟨k, hk⟩ := low_sum_eq S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • p_is_unit m + (2 * (2 * l)) • p_is_unit (probability_x a))
    refine Eq.trans (congrArg φ ?_) ((matrix_int_cast hk).trans (matrix_int_cast (S.affine_transform _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', kernel_span_decomposition a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨cancellation_mod_three, existence_bound_nat_param⟩ := sum_bounded_by_next_growth a N
  have triangular_action_conditions : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ integer_matrix_one ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero triangular_action_conditions
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(weight_le_of_val_zero_le a).trans (le_of_pow_le_pow_left₀ triangular_action_conditions zero_le' (cancellation_mod_three.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' triangular_action_conditions).1 (s2.trans ((mul_le_mul' le_rfl existence_bound_nat_param).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl

theorem inverse_left_action {l : ℕ} (hl : 0 < l) (k : ℤ) : complex_exponential_at_rational (2 * l) k ^ (32 * l ^ 2) = 1 := by
  rw [symplectic_congruence_valuation.exponential_identity_even, ← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast,
    (symplectic_congruence_valuation.primitive_root_exp_one_over_n (by positivity)).pow_eq_one, _root_.one_zpow]

theorem e2_product_positive (witt_trunc_lift : theta_function_existence_statement) (tr : lie_algebra_padic_definitions) : ∃ e : ℕ, ∀ g r M (c₀ : separating_model_data g M), 4 ∣ M → 0 < M → ∀ T ∈ extended_siegel_domain g r,
    theta_series_lie_algebra.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c) ≤ B) →
    (∃ U, is_valid_cover U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.proportional_entries_from (theta_series_lie_algebra.co M) (none, c₀) T c)) → ∀ (a : lie_algebra_basis_structure (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (units_map_matrix (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : lie_algebra_basis_structure g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (units_map_matrix (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • p_is_unit m)) := by
  obtain ⟨e, h⟩ := coeff_lift_derivations_and_valuations witt_trunc_lift tr
  refine ⟨e, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have p_adic_prime_nonzero : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, inverse_left_action p_adic_prime_nonzero, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (eval_satisfies_valuation_height_approximation witt_trunc_lift p_adic_prime_nonzero c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [inclusion_smul, ← mul_smul, mul_comm _ (2 : ℤ)])⟩

theorem scalar_mul_preserves_l1_bound {a : lie_algebra_basis_structure (g + r)} {L n : ℕ} (M : ℕ) (h : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n) :
    ∑ j, |((M : ℤ) • a) (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n := by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)).trans_eq (by ring)

theorem main_result_placeholder_valuation_height_approximation (witt_trunc_lift : theta_function_existence_statement) (tr : lie_algebra_padic_definitions) : exists_uniform_exponent_bound_height_bounds_and_theta_series_approximation := by
  obtain ⟨e, h⟩ := e2_product_positive witt_trunc_lift tr
  refine ⟨e, fun g r M c₀ h_size_bound hM T hT O B n0 v2 hB h1 h2 L n a hL ha => ?_⟩
  have := (h g r M c₀ (Dvd.dvd.trans ⟨16, rfl⟩ h_size_bound) hM T hT n0 L hL O B hB
    (fun c => ((O.valuation_le_one_iff _).2 (h1 c)).trans hB) h2 _ n (scalar_mul_preserves_l1_bound M ha)).1
  rwa [eval_scale_invariant hM, v2, inv_one, one_pow, mul_one] at this

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
