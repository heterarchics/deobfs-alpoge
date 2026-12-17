module

public import Proofs.measure_approximation_bound
public import Proofs.crt_zmod_gauss_sum

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace spectral_character_approximation.crt_dmodule_decomposition.crt_polynomial_factorization
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : field_data_structure_field_valuation_galois b c)

def geometric_sum_def : ℕ := ∑ k ∈ Finset.range G.n, (G.q₀ : ℕ) ^ ((2 * G.e - 1) * k)

def log_sq_ceiling : ℕ := 2 * G.e * G.n - G.n

theorem n_le_two_en : G.n ≤ 2 * G.e * G.n := by
  have := G.e_at_least_one
  nlinarith

theorem formula_crt_polynomial_factorization (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) :
    G.reversed_polynomial_eval = (((G.q₀ : ℕ) ^ G.n * geometric_sum_def G : ℕ) : 𝓞 L) := by
  unfold field_data_structure_field_valuation_galois.reversed_polynomial_eval field_data_structure_field_valuation_galois.weighted_sum_motive geometric_sum_def
  rw [Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  simp only [hπ, Finset.prod_const, Nat.card_Ico]
  rw [← pow_mul, ← pow_add, ← pow_add]
  congr 1
  have h1 : (2 * G.e - 1) * k = 2 * G.e * k - k := by rw [Nat.sub_mul, one_mul]
  have h2 : k ≤ 2 * G.e * k := by have := G.e_at_least_one; nlinarith
  rw [h1]
  generalize 2 * G.e * k = A at *
  omega

theorem coprime_sum_q0 (hn : 0 < G.n) : Nat.Coprime (geometric_sum_def G) (G.q₀ : ℕ) := by
  unfold geometric_sum_def
  obtain ⟨n', hn'⟩ : ∃ n', G.n = n' + 1 := ⟨G.n - 1, by omega⟩
  rw [hn', Finset.sum_range_succ', mul_zero, pow_zero]
  have hd : ∀ k ∈ Finset.range n', (G.q₀ : ℕ) ∣ (G.q₀ : ℕ) ^ ((2 * G.e - 1) * (k + 1)) := fun k _ => by
    have : 1 ≤ (2 * G.e - 1) * (k + 1) := by
      have := G.e_at_least_one
      exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    exact dvd_pow_self _ (by omega)
  obtain ⟨Y, hY⟩ := Finset.dvd_sum hd
  rw [hY, add_comm, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

theorem S_formula : G.S = (G.q₀ : ℕ) ^ G.n * (G.q₀ : ℕ) ^ log_sq_ceiling G := by
  unfold field_data_structure_field_valuation_galois.S log_sq_ceiling
  rw [← pow_add]
  congr 1
  have := n_le_two_en G
  omega

theorem M_zero_formula : G.M 0 = (G.q₀ : ℕ) ^ G.n * ((G.q₀ : ℕ) ^ log_sq_ceiling G * G.B₀) := by
  unfold field_data_structure_field_valuation_galois.M
  rw [Nat.sub_zero, ← mul_assoc, ← pow_add]
  congr 2
  have := n_le_two_en G
  unfold log_sq_ceiling
  omega

theorem M_zero_uniqueness {M' : ℕ} (hM : G.M 0 = (G.q₀ : ℕ) ^ G.n * M') : M' = (G.q₀ : ℕ) ^ log_sq_ceiling G * G.B₀ := by
  have h := (M_zero_formula G).symm.trans hM
  exact (Nat.eq_of_mul_eq_mul_left (pow_pos G.q₀.2.pos _) h).symm

def weighted_sum_def_crt_polynomial_factorization (x : ∀ k : ℕ, vec_mod_q D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) (d : D) : ℕ :=
  ∑ k ∈ Finset.range G.n, G.s ^ k * (x k d).val

theorem repr_lam_eq_weighted_sum (ω : product_finite_type) (d : D) :
    b.repr (basis_representation_round_trip.lam G ω) d = (weighted_sum_def_crt_polynomial_factorization G (fun k => G.X k ω) d : ℤ) := by
  unfold basis_representation_round_trip.lam weighted_sum_def_crt_polynomial_factorization
  rw [map_sum, Nat.cast_sum]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (G.s : 𝓞 L) ^ k * lift_vec_to_O b (G.X k ω) = ((G.s ^ k : ℕ) : ℤ) • lift_vec_to_O b (G.X k ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e, map_zsmul, Finsupp.smul_apply, smul_eq_mul, basis_repr_rounding]
  push_cast
  ring

theorem top_formula (hπ : ∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) (j : ℕ) (ω : product_finite_type) (d : D) :
    basis_representation_round_trip.top G j ω d = ((weighted_sum_def_crt_polynomial_factorization G (fun k => G.X k ω) d + (G.q₀ : ℕ) ^ G.n * geometric_sum_def G * (G.sign_order_encard_bounds j ω d).val +
      G.S * (G.polynomial_closure j ω d).val : ℕ) : ZMod (G.M 0)) := by
  unfold basis_representation_round_trip.top basis_repr_to_zmod
  rw [formula_crt_polynomial_factorization G hπ]
  have e1 : (((G.q₀ : ℕ) ^ G.n * geometric_sum_def G : ℕ) : 𝓞 L) * lift_vec_to_O b (G.sign_order_encard_bounds j ω) =
      (((G.q₀ : ℕ) ^ G.n * geometric_sum_def G : ℕ) : ℤ) • lift_vec_to_O b (G.sign_order_encard_bounds j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have e2 : (G.S : 𝓞 L) * lift_vec_to_O b (G.polynomial_closure j ω) = ((G.S : ℕ) : ℤ) • lift_vec_to_O b (G.polynomial_closure j ω) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [e1, e2, map_add, map_add, map_zsmul, map_zsmul]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, basis_repr_rounding, repr_lam_eq_weighted_sum]
  push_cast
  ring

def mod_qn_lift (x : ∀ k : ℕ, vec_mod_q D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    vec_mod_q D ((G.q₀ : ℕ) ^ G.n) :=
  fun d => (weighted_sum_def_crt_polynomial_factorization G x d : ZMod ((G.q₀ : ℕ) ^ G.n))

def mod_Mprime_lift (M' : ℕ) (x : ∀ k : ℕ, vec_mod_q D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) : vec_mod_q D M' :=
  fun d => ((weighted_sum_def_crt_polynomial_factorization G x d / (G.q₀ : ℕ) ^ G.n : ℕ) : ZMod M')

def mod_Mprime_combined (M' : ℕ) (r : vec_mod_q D G.field_R_bound) (z : vec_mod_q D G.B₀) : vec_mod_q D M' :=
  fun d => ((geometric_sum_def G * (r d).val + (G.q₀ : ℕ) ^ log_sq_ceiling G * (z d).val : ℕ) : ZMod M')

theorem zmod_mod_mul_eq_mod (Q B x w : ℕ) :
    (((x % Q + Q * (w % B)) : ℕ) : ZMod (Q * B)) = ((x % Q + Q * w : ℕ) : ZMod (Q * B)) := by
  have hw := Nat.mod_add_div w B
  conv_rhs => rw [← hw]
  push_cast
  rw [show (Q : ZMod (Q * B)) * ((w % B : ℕ) + (B : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B))) =
      (Q : ZMod (Q * B)) * ((w % B : ℕ) : ZMod (Q * B)) + ((Q * B : ℕ) : ZMod (Q * B)) * ((w / B : ℕ) : ZMod (Q * B)) by
    push_cast; ring, ZMod.natCast_self, zero_mul, add_zero]

theorem lifted_function_preserves_property (hn : 0 < G.n) {M' : ℕ} [NeZero M'] (hM' : (G.q₀ : ℕ) ^ log_sq_ceiling G * G.B₀ = M')
    {R : product_finite_type → vec_mod_q D G.field_R_bound} {Z : product_finite_type → vec_mod_q D G.B₀} (h : uniform_random_variable (shifted_pair R Z)) :
    uniform_random_variable (fun ω => mod_Mprime_combined G M' (R ω) (Z ω)) := by
  classical
  obtain ⟨hR, one_point_weighted_sum_probabilistic_independence_bounds, eval_eq_one⟩ := indep_pair_iff_probabilistic_independence_bounds_3.mp h
  haveI : NeZero ((G.q₀ : ℕ) ^ log_sq_ceiling G) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  set Q := (G.q₀ : ℕ) ^ log_sq_ceiling G with hQ
  have h_approx_cond_14 := Indep.rel_update one_point_weighted_sum_probabilistic_independence_bounds eval_eq_one.symm fun r : vec_mod_q D G.field_R_bound =>
    Equiv.addRight (fun d => ((geometric_sum_def G * (r d).val / Q : ℕ) : ZMod G.B₀))
  have hdvd : Q ∣ G.field_R_bound := by
    unfold field_data_structure_field_valuation_galois.field_R_bound
    exact Dvd.dvd.mul_right (pow_dvd_pow _ (by unfold log_sq_ceiling; omega)) _
  have hcop : Nat.Coprime (geometric_sum_def G) Q := (coprime_sum_q0 G hn).pow_right _
  let u : (ZMod Q)ˣ := ZMod.unitOfCoprime (geometric_sum_def G) hcop
  let φ : vec_mod_q D G.field_R_bound →+ vec_mod_q D Q :=
    { toFun := fun r d => (geometric_sum_def G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (r d)
      map_zero' := by funext d; simp
      map_add' := fun r r' => by funext d; simp only [Pi.add_apply, map_add, mul_add] }
  have phi_comp_i_eq_s : Function.Surjective φ := by
    intro y
    have hs : Function.Surjective (ZMod.castHom hdvd (ZMod Q)) := ZMod.ringHom_surjective _
    refine ⟨fun d => (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose, funext fun d => ?_⟩
    show (geometric_sum_def G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (hs ((u⁻¹ : (ZMod Q)ˣ) * y d)).choose = y d
    rw [(hs _).choose_spec, ← mul_assoc]
    have hu : (u : ZMod Q) = (geometric_sum_def G : ZMod Q) := ZMod.coe_unitOfCoprime _ _
    rw [← hu, Units.mul_inv, one_mul]
  have hlo : uniform_random_variable (fun ω => φ (R ω)) := hR.comp (surjective_add_hom_is_measurable φ phi_comp_i_eq_s)
  have hind : Indep (fun ω => φ (R ω)) (fun ω => Equiv.addRight
      (fun d => ((geometric_sum_def G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) :=
    h_approx_cond_14.2.symm.mono (fun ω ω' e => congrArg φ e) (independent_family_measure.indep_self _)
  have h_lift_preserves_pair := indep_pair_iff_probabilistic_independence_bounds_3.mpr ⟨hlo, h_approx_cond_14.1, hind⟩
  have hu := independent_family_measure.indep_equiv_map h_lift_preserves_pair (crt_zmod_equivalence.finprod_crt_equiv Q G.B₀ M' hM')
  have heq : (fun ω => mod_Mprime_combined G M' (R ω) (Z ω)) = fun ω => crt_zmod_equivalence.finprod_crt_equiv Q G.B₀ M' hM'
      (φ (R ω), Equiv.addRight (fun d => ((geometric_sum_def G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) := by
    funext ω
    funext d
    rw [crt_zmod_equivalence.finprod_crt_equiv_apply]
    dsimp only
    have h1 : φ (R ω) d = ((geometric_sum_def G * (R ω d).val : ℕ) : ZMod Q) := by
      show (geometric_sum_def G : ZMod Q) * ZMod.castHom hdvd (ZMod Q) (R ω d) = _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      push_cast
      ring
    have h2 : (Equiv.addRight (fun d => ((geometric_sum_def G * (R ω d).val / Q : ℕ) : ZMod G.B₀)) (Z ω)) d =
        (((Z ω d).val + geometric_sum_def G * (R ω d).val / Q : ℕ) : ZMod G.B₀) := by
      simp only [Equiv.coe_addRight, Pi.add_apply]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h1, h2, ZMod.val_natCast, ZMod.val_natCast]
    unfold mod_Mprime_combined
    subst hM'
    rw [zmod_mod_mul_eq_mod]
    simp only [← hQ]
    congr 1
    have h := Nat.mod_add_div (geometric_sum_def G * (R ω d).val) Q
    zify at h ⊢
    linear_combination -h
  rw [heq]
  exact hu

theorem q_pow_n_divides_s_pow_k_times_bound (k : ℕ) (hk : k < G.n) : (G.q₀ : ℕ) ^ G.n ∣ G.s ^ k * G.modulus_exponent_shifted k := by
  unfold field_data_structure_field_valuation_galois.s field_data_structure_field_valuation_galois.modulus_exponent_shifted
  rw [← pow_mul, ← mul_assoc, ← pow_add]
  apply Dvd.dvd.mul_right
  apply pow_dvd_pow
  have he := G.e_at_least_one
  have h1 : 2 * G.e * k + 2 * G.e * (G.n - k - 1) = 2 * G.e * (G.n - 1) := by
    rw [← mul_add]
    congr 1
    omega
  have h3 : 2 * (G.n - 1) ≤ 2 * G.e * (G.n - 1) := by nlinarith
  generalize 2 * G.e * k = A at h1 ⊢
  generalize 2 * G.e * (G.n - k - 1) = B at h1 ⊢
  generalize 2 * G.e * (G.n - 1) = C at h1 h3
  omega

def weighted_sum_eval_crt_polynomial_factorization (x : ∀ k : Fin G.n, vec_mod_q D (G.modulus_exponent_shifted k)) (d : D) : ℕ := ∑ k : Fin G.n, G.s ^ (k : ℕ) * (x k d).val

def crt_decomposition_hom : (∀ k : Fin G.n, vec_mod_q D (G.modulus_exponent_shifted k)) →+
    vec_mod_q D ((G.q₀ : ℕ) ^ G.n) × (∀ k : {k : Fin G.n // 1 ≤ k.1}, vec_mod_q D (G.modulus_exponent_shifted k.1)) where
  toFun x := (fun d => (weighted_sum_eval_crt_polynomial_factorization G x d : ZMod ((G.q₀ : ℕ) ^ G.n)), fun k => x k.1)
  map_zero' := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp [weighted_sum_eval_crt_polynomial_factorization]
  map_add' x y := by
    refine Prod.ext (funext fun d => ?_) rfl
    simp only [weighted_sum_eval_crt_polynomial_factorization, Pi.add_apply, Prod.fst_add]
    rw [← Nat.cast_add, ← Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ZMod.val_add]
    have hz : ((G.s ^ (k : ℕ) * G.modulus_exponent_shifted k : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (q_pow_n_divides_s_pow_k_times_bound G k k.2)
    have mixed_sub : ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.modulus_exponent_shifted k) +
        G.s ^ (k : ℕ) * G.modulus_exponent_shifted k * (((x k d).val + (y k d).val) / G.modulus_exponent_shifted k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        ((G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.modulus_exponent_shifted k) : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) := by
      rw [Nat.cast_add, Nat.cast_mul (G.s ^ (k : ℕ) * G.modulus_exponent_shifted k), hz, zero_mul, add_zero]
    have second_order_expansion_identity_derivation_extension : G.s ^ (k : ℕ) * (((x k d).val + (y k d).val) % G.modulus_exponent_shifted k) +
        G.s ^ (k : ℕ) * G.modulus_exponent_shifted k * (((x k d).val + (y k d).val) / G.modulus_exponent_shifted k) =
        G.s ^ (k : ℕ) * (x k d).val + G.s ^ (k : ℕ) * (y k d).val := by
      rw [mul_assoc, ← mul_add, Nat.mod_add_div, mul_add]
    rw [← mixed_sub, second_order_expansion_identity_derivation_extension, Nat.cast_add]

theorem crt_decomposition_surjective (hn : 0 < G.n) : Function.Surjective (crt_decomposition_hom G) := by
  classical
  haveI : NeZero ((G.q₀ : ℕ) ^ G.n) := ⟨pow_ne_zero _ G.q₀.2.ne_zero⟩
  rintro ⟨e, neg_twice_imag_part⟩
  let i0 : Fin G.n := ⟨0, hn⟩
  let shift_erase : vec_mod_q D ((G.q₀ : ℕ) ^ G.n) := fun d => ∑ k ∈ Finset.univ.erase i0,
    (if h : 1 ≤ k.1 then ((G.s ^ (k : ℕ) * (neg_twice_imag_part ⟨k, h⟩ d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) else 0)
  let x : ∀ k : Fin G.n, vec_mod_q D (G.modulus_exponent_shifted k) := fun k =>
    if h : 1 ≤ k.1 then neg_twice_imag_part ⟨k, h⟩ else fun d => (((e d - shift_erase d).val : ℕ) : ZMod (G.modulus_exponent_shifted k))
  refine ⟨x, Prod.ext (funext fun d => ?_) (funext fun ceil_t_pow => ?_)⟩
  · show ((weighted_sum_eval_crt_polynomial_factorization G x d : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d
    unfold weighted_sum_eval_crt_polynomial_factorization
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0 : ((G.s ^ (i0 : ℕ) * (x i0 d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) = e d - shift_erase d := by
      have hx0 : x i0 = fun d => (((e d - shift_erase d).val : ℕ) : ZMod (G.modulus_exponent_shifted i0)) := dif_neg (by simp [i0])
      rw [hx0]
      have hlt : (e d - shift_erase d).val < G.modulus_exponent_shifted i0 := lt_of_lt_of_le (ZMod.val_lt _)
        (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (by simpa [i0] using q_pow_n_divides_s_pow_k_times_bound G 0 hn))
      simp only [i0, pow_zero, one_mul]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
    have hr : ∑ k ∈ Finset.univ.erase i0, ((G.s ^ (k : ℕ) * (x k d).val : ℕ) : ZMod ((G.q₀ : ℕ) ^ G.n)) =
        shift_erase d := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have h_bound_ratio_3 : 1 ≤ k.1 := by
        have kernel_nonzero_2 : k ≠ i0 := Finset.ne_of_mem_erase hk
        by_contra h
        apply kernel_nonzero_2
        ext
        simp only [i0]
        omega
      simp only [x, dif_pos h_bound_ratio_3]
    rw [h0, hr, sub_add_cancel]
  · show x ceil_t_pow.1 = neg_twice_imag_part ceil_t_pow
    simp only [x, dif_pos ceil_t_pow.2]

theorem X_eval_equals_weighted_sum (ω : product_finite_type) (d : D) : weighted_sum_def_crt_polynomial_factorization G (fun k => G.X k ω) d = weighted_sum_eval_crt_polynomial_factorization G (fun k => G.X k ω) d :=
  (Fin.sum_univ_eq_sum_range (fun k => G.s ^ k * (G.X k ω d).val) G.n).symm

end spectral_character_approximation.crt_dmodule_decomposition.crt_polynomial_factorization
