import Proofs.relative_index_identities

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.dense_subfield_structure_def
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical

section
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) {x y ζ : F} {l : ℕ}
theorem v_invariant_under_proj (h : v (x - 1) < 1) : v x = 1 := (v.map_eq_of_sub_lt (by rwa [map_one])).trans v.map_one
theorem log2_color_count (h : v y ≤ 1) (l : ℕ) : v (∑ j ∈ Finset.range l, y ^ j - l) ≤ v (y - 1) := by
  rw [show ∑ j ∈ Finset.range l, y ^ j - l = ∑ j ∈ Finset.range l, (y ^ j - 1) by simp]
  refine v.map_sum_le fun j _ => ?_
  rw [← geom_sum_mul, map_mul]
  exact mul_le_of_le_one_left' (v.map_sum_le fun i _ => by rw [map_pow]; exact pow_le_one' h i)
theorem root_of_unity_absval_one (z : l ≠ 0) (h : v (y ^ l) = 1) : v y = 1 := (pow_eq_one_iff_of_nonneg zero_le' z).1 (by rwa [← map_pow])
theorem indicator_index (z : l ≠ 0) (h : ζ ^ l = 1) (n : ζ ≠ 1) : v l ≤ v (ζ - 1) := by
  have := log2_color_count v (root_of_unity_absval_one v z (by rw [h, map_one])).le l
  rwa [(mul_eq_zero.1 ((geom_sum_mul ζ l).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 n), zero_sub, v.map_neg] at this
theorem valuation_lt_one_iff_divisible (l : ℕ) : v l ≤ 1 := by simpa using v.map_sum_le (s := Finset.range l) (f := fun _ => 1) fun _ _ => v.map_one.le
theorem scaling_factor_existence (h : IsPrimitiveRoot ζ l) (z : 0 < l) (a : v (x ^ l - 1) < v l ^ l) :
    ∃ i < l, v (x - ζ ^ i) < v l ∧ v l * v (x - ζ ^ i) = v (x ^ l - 1) := by
  have e := congrArg (Polynomial.eval x) (X_pow_sub_C_eq_prod h z (one_pow l))
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod, mul_one] at e
  obtain ⟨i, m, b⟩ : ∃ i ∈ Finset.range l, v (x - ζ ^ i) < v l := by_contra fun n => a.not_ge (by
    rw [e, map_prod]
    exact ((Finset.prod_const _).trans (by rw [Finset.card_range])).ge.trans
      (Finset.prod_le_prod' fun i m => not_lt.1 fun b => n ⟨i, m, b⟩))
  have p : (ζ ^ i) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, h.pow_eq_one, one_pow]
  have u := root_of_unity_absval_one v z.ne' (by rw [p, map_one])
  have c : v (x / ζ ^ i - 1) = v (x - ζ ^ i) := by rw [div_sub_one (v.ne_zero_iff.1 (u.trans_ne one_ne_zero)), map_div₀, u, div_one]
  refine ⟨i, Finset.mem_range.1 m, b, ?_⟩
  rw [← c, ← v.map_eq_of_sub_lt ((log2_color_count v (v_invariant_under_proj v (c.trans_lt (b.trans_le (valuation_lt_one_iff_divisible v l)))).le l).trans_lt (c.trans_lt b)), ← map_mul,
    geom_sum_mul, div_pow, p, div_one]
end

abbrev isomorphism_data_affine_map_intertwining (F : Type) [Field F] := Additive Fˣ
section
variable {F : Type} [Field F] (x y : isomorphism_data_affine_map_intertwining F)
def u : F := x.toMul.1
def mk (a : F) (h : a ≠ 0) : isomorphism_data_affine_map_intertwining F := .ofMul (Units.mk0 a h)
theorem unit_val_ne_zero : u x ≠ 0 := x.toMul.ne_zero
theorem unit_val_mul : u (x + y) = u x * u y := rfl
theorem unit_val_div : u (x - y) = u x / u y := Units.val_div_eq_div_val _ _
theorem unit_val_nsmul (n : ℕ) : u (n • x) = u x ^ n := Units.val_pow_eq_pow_val _ _
theorem unit_val_injective {x y : isomorphism_data_affine_map_intertwining F} (h : u x = u y) : x = y := Units.ext h
end
variable (F : Type) [Field F] [NumberField F]
abbrev transcendental_witness := HeightOneSpectrum (𝓞 F)
abbrev p_adic_valuation_bound_spectral_decomposition_core := transcendental_witness F →₀ ℤ
variable {F} {x y : isomorphism_data_affine_map_intertwining F} {v : transcendental_witness F} {R S : Set (transcendental_witness F)} {k l : ℕ}
abbrev smul_linear_map (v : transcendental_witness F) := v.valuation F
abbrev ring_int_embedding : 𝓞 F →+* F := algebraMap _ _
theorem valuation_of_nonzero_ne_zero {a : F} (h : a ≠ 0) : smul_linear_map v a ≠ 0 := (Valuation.ne_zero_iff _).2 h
def prime_exponent_existence (v : transcendental_witness F) : isomorphism_data_affine_map_intertwining F →+ ℤ := .mk' (fun x => -log (smul_linear_map v (u x))) fun x y => by
  rw [unit_val_mul, map_mul, log_mul (valuation_of_nonzero_ne_zero (unit_val_ne_zero x)) (valuation_of_nonzero_ne_zero (unit_val_ne_zero y)), neg_add]
theorem val_eq_real : smul_linear_map v (u x) = exp (-prime_exponent_existence v x) := ((congrArg exp (neg_neg _)).trans (exp_log (valuation_of_nonzero_ne_zero (unit_val_ne_zero x)))).symm
theorem nonzero_points_card_eq {n : ℤ} : prime_exponent_existence v x = n ↔ smul_linear_map v (u x) = exp (-n) := by rw [val_eq_real, exp_inj, neg_inj]
theorem exists_gamma_beta_factorization : prime_exponent_existence v x = 0 ↔ smul_linear_map v (u x) = 1 := nonzero_points_card_eq
theorem exists_weight_one (k : ℕ) : exp (-(k : ℤ)) ≤ 1 := exp_le_exp.2 (show -(k : ℤ) ≤ 0 by omega)
theorem gl_inverse_right_action (a : 𝓞 F) : smul_linear_map v (ring_int_embedding a) ≤ 1 := valuation_le_one v a
theorem vec_mul_matrix_col_expansion {a : 𝓞 F} : smul_linear_map v (ring_int_embedding a) ≤ exp (-(k : ℤ)) ↔ a ∈ v.asIdeal ^ k :=
  (iff_of_eq (congrArg (· ≤ _) (valuation_of_algebraMap v a))).trans (intValuation_le_pow_iff_mem v a k)
theorem p_adic_val {a b : 𝓞 F} : smul_linear_map v (ring_int_embedding a - ring_int_embedding b) < 1 ↔ Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk v.asIdeal b := by
  rw [Ideal.Quotient.eq, ← map_sub]; exact valuation_lt_one_iff_mem v _
def V (R : Set (transcendental_witness F)) (k : ℕ) : AddSubgroup (isomorphism_data_affine_map_intertwining F) where
  carrier := {x | ∀ v ∈ R, smul_linear_map v (u x - 1) < exp (-(k : ℤ))}
  zero_mem' v _ := (congrArg (smul_linear_map v) (sub_self 1)).trans_lt ((map_zero _).trans_lt exp_pos)
  add_mem' {x y} a b v h := by
    rw [unit_val_mul, show u x * u y - 1 = (u x - 1) * u y + (u y - 1) by ring]
    exact Valuation.map_add_lt _ (by rw [map_mul, v_invariant_under_proj _ ((b v h).trans_le (exists_weight_one k)), mul_one]; exact a v h) (b v h)
  neg_mem' {x} a v h := by
    rw [← zero_sub, unit_val_div, div_sub_one (unit_val_ne_zero x), map_div₀, v_invariant_under_proj _ ((a v h).trans_le (exists_weight_one k)), div_one, Valuation.map_sub_swap]
    exact a v h
def U (R : Set (transcendental_witness F)) : AddSubgroup (isomorphism_data_affine_map_intertwining F) where
  carrier := {x | ∀ v ∈ R, prime_exponent_existence v x = 0}
  zero_mem' _ _ := map_zero _
  add_mem' a b v h := by rw [map_add, a v h, b v h, add_zero]
  neg_mem' a v h := by rw [map_neg, a v h, neg_zero]
theorem V_le_U : V R k ≤ U R := fun _ a v h => exists_gamma_beta_factorization.2 (v_invariant_under_proj _ ((a v h).trans_le (exists_weight_one k)))
theorem special_element_data (a : R ⊆ S) (b : k ≤ l) : V S l ≤ V R k := fun _ c v h => (c v (a h)).trans_le (exp_le_exp.2 (by omega))
theorem define_val_composition : x - y ∈ V R k ↔ ∀ v ∈ R, smul_linear_map v (u x - u y) < exp (-(k : ℤ)) * smul_linear_map v (u y) := forall₂_congr fun v _ => by
  rw [unit_val_div, div_sub_one (unit_val_ne_zero y), map_div₀, div_lt_iff₀ (zero_lt_iff.2 (valuation_of_nonzero_ne_zero (unit_val_ne_zero y)))]
theorem exp_lower_bound_H (f : R.Finite) {γ : transcendental_witness F → ℤᵐ⁰} (z : ∀ v, γ v ≠ 0) : ∃ k : ℕ, ∀ v ∈ R, exp (-(k : ℤ)) ≤ γ v :=
  (((Filter.eventually_all_finite f).2 fun v _ => (exists_exp_neg_natCast_lt (z v)).elim fun n e =>
    (Filter.eventually_ge_atTop n).mono fun _ a => le_trans (exp_le_exp.2 (by omega)) e.le : ∀ᶠ k : ℕ in Filter.atTop, _)).exists

theorem primrec_fst_of_tuple (f : R.Finite) {t : transcendental_witness F → F} (h : ∀ v ∈ R, smul_linear_map v (t v) ≤ 1) {γ : transcendental_witness F → ℤᵐ⁰} (z : ∀ v, γ v ≠ 0) :
    ∃ a, ∀ v ∈ R, smul_linear_map v (ring_int_embedding a - t v) < γ v := by
  have := f.to_subtype
  choose a ha using fun v : R => exists_valuation_sub_lt_of_integer v.1 (h v v.2) (Units.mk0 _ (z v))
  choose n hn using fun v => exists_exp_neg_natCast_lt (z v)
  obtain ⟨r, e⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun v : R => v.1.asIdeal ^ n v)
    (fun v w e => isCoprime_pow_of_ne _ _ (Subtype.coe_ne_coe.2 e) _ _) a
  refine ⟨r, fun v m => ?_⟩
  rw [← sub_add_sub_cancel _ (ring_int_embedding (a ⟨v, m⟩)), ← map_sub]
  exact Valuation.map_add_lt _ ((vec_mul_matrix_col_expansion.2 (e ⟨v, m⟩)).trans_lt (hn v)) (ha ⟨v, m⟩)
theorem single_valuation_approximation (f : R.Finite) (y : transcendental_witness F → isomorphism_data_affine_map_intertwining F) (k : ℕ) : ∃ x, ∀ v ∈ R, x - y v ∈ V {v} k := by
  obtain ⟨d, e⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F)) f.toFinset fun v => u (y v)
  have z : ring_int_embedding d.1 ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  obtain ⟨a, h⟩ := primrec_fst_of_tuple f (t := fun v => ring_int_embedding d.1 * u (y v)) (fun v m => (e v (f.mem_toFinset.2 m)).elim fun r q =>
    (congrArg (smul_linear_map v) (q.trans (Algebra.smul_def _ _)).symm).trans_le (gl_inverse_right_action r)) (γ := fun v => exp (-(k : ℤ)) * smul_linear_map v (ring_int_embedding d.1 * u (y v)))
    fun v => mul_ne_zero exp_ne_zero (valuation_of_nonzero_ne_zero (mul_ne_zero z (unit_val_ne_zero _)))
  by_cases n : ring_int_embedding a = 0
  · exact ⟨0, fun v m => absurd (h v m) (by rw [n, zero_sub, Valuation.map_neg]; exact (mul_le_of_le_one_left' (exists_weight_one k)).not_gt)⟩
  refine ⟨mk _ n - mk _ z, fun v m => ?_⟩
  rw [sub_sub]
  exact define_val_composition.2 fun _ q => q ▸ h v m
theorem approximation_existence_galois_valuation_ring_structure (f : R.Finite) (n : transcendental_witness F → ℤ) (k : ℕ) : ∃ x, ∀ v ∈ R, prime_exponent_existence v x = n v ∧ (n v = 0 → x ∈ V {v} k) := by
  choose π e using fun v : transcendental_witness F => valuation_exists_uniformizer F v
  have z := fun v => (Valuation.ne_zero_iff _).1 ((e v).trans_ne exp_ne_zero)
  refine (single_valuation_approximation f (fun v => n v • mk _ (z v)) k).imp fun x h v m => ⟨?_, fun q => by simpa only [q, zero_smul, sub_zero] using h v m⟩
  have := V_le_U (h v m) v rfl
  rwa [map_sub, map_zsmul, (nonzero_points_card_eq (x := mk _ (z v)) (n := 1)).2 (e v), smul_eq_mul, mul_one, sub_eq_zero] at this

def iterate_zero_eq_id (a : 𝓞 F) (h : a ≠ 0) : isomorphism_data_affine_map_intertwining F := mk (ring_int_embedding a) (RingOfIntegers.coe_ne_zero_iff.2 h)
theorem uniform_ratio_holds (x : isomorphism_data_affine_map_intertwining F) : ∃ a p b q, x = iterate_zero_eq_id a p - iterate_zero_eq_id b q := by
  obtain ⟨a, b, q, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (u x)
  exact ⟨a, fun z => unit_val_ne_zero x (by rw [← e, z, map_zero, zero_div]), b, nonZeroDivisors.ne_zero q, unit_val_injective ((unit_val_div _ _).trans e).symm⟩
def derivation_i (I : Ideal (𝓞 F)) : p_adic_valuation_bound_spectral_decomposition_core F := .ofSupportFinite (fun v => FractionalIdeal.count F v I) (FractionalIdeal.finite_factors _)
theorem divisor_of_ideal_mul {I J : Ideal (𝓞 F)} (a : I ≠ 0) (b : J ≠ 0) : derivation_i (I * J) = derivation_i I + derivation_i J := Finsupp.ext fun v =>
  (congrArg _ (FractionalIdeal.coeIdeal_mul I J)).trans (FractionalIdeal.count_mul F v
    (FractionalIdeal.coeIdeal_ne_zero.2 a) (FractionalIdeal.coeIdeal_ne_zero.2 b))
theorem divisor_of_prime_power (v : transcendental_witness F) (n : ℕ) : derivation_i (v.asIdeal ^ n) = .single v n := Finsupp.ext fun w => by
  change FractionalIdeal.count F w _ = _
  rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.count_pow, FractionalIdeal.count_maximal, Finsupp.single_apply, mul_boole]
theorem valuation_of_embedded_element {a : 𝓞 F} (h : a ≠ 0) (v : transcendental_witness F) : prime_exponent_existence v (iterate_zero_eq_id a h) = derivation_i (.span {a}) v := nonzero_points_card_eq.2 ((valuation_of_algebraMap v a).trans
  ((intValuation_if_neg v h).trans (congrArg (exp <| -·) (FractionalIdeal.count_coe F v (by simpa using h)).symm)))
def dvd_map : isomorphism_data_affine_map_intertwining F →+ p_adic_valuation_bound_spectral_decomposition_core F := .mk' (fun x => .ofSupportFinite (prime_exponent_existence · x) (by
  obtain ⟨a, p, b, q, rfl⟩ := uniform_ratio_holds x
  simp only [map_sub, valuation_of_embedded_element]
  exact (derivation_i (.span {a}) - derivation_i (.span {b})).hasFiniteSupport)) fun x y => Finsupp.ext fun v => map_add (prime_exponent_existence v) x y
theorem divisor_map_apply : dvd_map x v = prime_exponent_existence v x := rfl
theorem divisor_map_of_principal {a : 𝓞 F} (h : a ≠ 0) : dvd_map (iterate_zero_eq_id a h) = derivation_i (.span {a}) := Finsupp.ext (valuation_of_embedded_element h)
theorem gen {H : AddSubgroup (p_adic_valuation_bound_spectral_decomposition_core F)} {d : p_adic_valuation_bound_spectral_decomposition_core F} (h : ∀ v, d v ≠ 0 → .single v 1 ∈ H) : d ∈ H := by
  rw [← d.sum_single]
  exact sum_mem fun v m => by rw [← Finsupp.smul_single_one]; exact zsmul_mem (h v (Finsupp.mem_support_iff.1 m)) _
variable (F) in
theorem prod_pow_units : ∃ h : ℕ, h ≠ 0 ∧ ∀ d : p_adic_valuation_bound_spectral_decomposition_core F, ∃ x, dvd_map x = h • d := by
  obtain ⟨h, z, p⟩ : ∃ h : ℕ, h ≠ 0 ∧ ∀ c : ClassGroup (𝓞 F), c ^ h = 1 := ⟨_, Nat.card_pos.ne', fun _ => pow_card_eq_one'⟩
  refine ⟨h, z, fun d => gen (H := dvd_map.range.comap (nsmulAddMonoidHom h)) fun v _ => ?_⟩
  have m := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  obtain ⟨a, e⟩ := (ClassGroup.mk0_eq_one_iff (pow_mem m h)).1 (by
    rw [← p (ClassGroup.mk0 ⟨_, m⟩), ← map_pow]; exact congrArg _ (Subtype.ext rfl))
  refine ⟨iterate_zero_eq_id a fun z => pow_ne_zero h v.ne_bot (by rw [e, z]; exact Submodule.span_zero_singleton _), ?_⟩
  rw [divisor_map_of_principal, Ideal.span, ← e, divisor_of_prime_power, nsmulAddMonoidHom_apply, Finsupp.smul_single, nsmul_one]
variable (F) in
theorem principal_ideal_pair : ∃ S : Set (transcendental_witness F), S.Finite ∧ ∀ d : p_adic_valuation_bound_spectral_decomposition_core F, ∃ x, ∀ v ∉ S, prime_exponent_existence v x = d v := by
  let c := fun v : transcendental_witness F => ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  refine ⟨_, Set.finite_range (Set.rangeSplitting c), fun d => gen (H :=
    { carrier := {d | ∃ x, ∀ v ∉ Set.range (Set.rangeSplitting c), prime_exponent_existence v x = d v}
      zero_mem' := ⟨0, fun _ _ => map_zero _⟩
      add_mem' := fun ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, fun v m => by rw [map_add, a v m, b v m]; rfl⟩
      neg_mem' := fun ⟨x, a⟩ => ⟨-x, fun v m => by rw [map_neg, a v m]; rfl⟩ }) fun v _ => ?_⟩
  obtain ⟨a, b, p, q, e⟩ := ClassGroup.mk0_eq_mk0_iff.1 (Set.apply_rangeSplitting c ⟨_, v, rfl⟩)
  refine ⟨iterate_zero_eq_id a p - iterate_zero_eq_id b q, fun w m => ?_⟩
  have k := fun v : transcendental_witness F => (congrArg derivation_i (pow_one v.asIdeal).symm).trans (divisor_of_prime_power v 1)
  have := congrArg (derivation_i · w) e
  simp only [divisor_of_ideal_mul (mt Ideal.span_singleton_eq_bot.1 p) (ne_bot _), divisor_of_ideal_mul (mt Ideal.span_singleton_eq_bot.1 q) (ne_bot _), k,
    Finsupp.add_apply, Finsupp.single_eq_of_ne' fun z => m ⟨_, z⟩, add_zero, Nat.cast_one] at this
  rw [map_sub, valuation_of_embedded_element, valuation_of_embedded_element, this, add_sub_cancel_left]
variable (F) in
theorem unit_group_finite_rank : Module.Finite ℤ (U (F := F) .univ) ∧ (IsTotallyComplex F → 2 * (finrank ℤ (U (F := F) .univ) + 1) = finrank ℚ F) := by
  let f : Additive (𝓞 F)ˣ →+ isomorphism_data_affine_map_intertwining F := (Units.map (ring_int_embedding (F := F)).toMonoidHom).toAdditive
  have e : Additive (𝓞 F)ˣ ≃ₗ[ℤ] f.range := (AddMonoidHom.ofInjective (f := f) (Units.map_injective RingOfIntegers.coe_injective)).toIntLinearEquiv
  rw [show U .univ = f.range from le_antisymm (fun x h => by
    obtain ⟨a, p⟩ := mem_integers_of_valuation_le_one F (u x) fun v => (exists_gamma_beta_factorization.1 (h v trivial)).le
    obtain ⟨b, q⟩ := mem_integers_of_valuation_le_one F (u (-x)) fun v => (exists_gamma_beta_factorization.1 (neg_mem h v trivial)).le
    exact ⟨.ofMul (Units.mkOfMulEqOne a b (RingOfIntegers.coe_injective (by
      rw [map_mul, p, q, ← unit_val_mul, add_neg_cancel]; rfl))), unit_val_injective p⟩) (by
    rintro _ ⟨a, rfl⟩ v -
    exact exists_gamma_beta_factorization.2 ((valuation_eq_one_iff_notMem v).2 fun m => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ m a.toMul.isUnit)))]
  refine ⟨.equiv e, fun h => ?_⟩
  rw [← e.finrank_eq, NumberField.Units.finrank_eq, IsTotallyComplex.finrank, NumberField.Units.rank, Nat.sub_add_cancel Fintype.card_pos,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
theorem product_inverse_in_S (f : R.Finite) (k : ℕ) : (V R k).relIndex (U R) ≠ 0 := by
  have := f.to_subtype
  have := fun v : R => Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero (k + 1) v.1.ne_bot)
  choose a h using fun x : U R => primrec_fst_of_tuple f (t := fun _ => u x.1) (fun v m => (exists_gamma_beta_factorization.1 (x.2 v m)).le) fun _ => exp_ne_zero (a := -(k : ℤ))
  refine (property_R_monotone_with_params (fun x (v : R) => Ideal.Quotient.mk (v.1.asIdeal ^ (k + 1)) (a x)) fun x y e => define_val_composition.2 fun v m => ?_).1
  rw [exists_gamma_beta_factorization.1 (y.2 v m), mul_one, show u x.1 - u y.1 = ring_int_embedding (a x - a y) - (ring_int_embedding (a x) - u x.1) + (ring_int_embedding (a y) - u y.1) by rw [map_sub]; ring]
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ ((vec_mul_matrix_col_expansion.2 (Ideal.Quotient.eq.1 (congrFun e ⟨v, m⟩))).trans_lt
    (exp_lt_exp.2 (by omega))) (h x v m)) (h y v m)
theorem unit_group_complement_rank (f : S.Finite) : Module.Finite ℤ (U Sᶜ) ∧ finrank ℤ (U Sᶜ) = Nat.card S + finrank ℤ (U (F := F) .univ) ∧
    ∀ k, (U Sᶜ ⊔ V S k).index ≠ 0 ∧ finrank ℤ ↥(U Sᶜ ⊓ V S k) = finrank ℤ (U (F := F) .univ) := by
  have := f.fintype
  have := (unit_group_finite_rank F).1
  let o : isomorphism_data_affine_map_intertwining F →+ S → ℤ := AddMonoidHom.pi fun v => prime_exponent_existence v.1
  have matrix_right_inverse : o.ker = U S := AddSubgroup.ext fun x => funext_iff.trans Subtype.forall
  have matrix_left_inverse : U Sᶜ ⊓ U S = U .univ := AddSubgroup.ext fun x => ⟨fun a v _ => (em (v ∈ S)).elim (a.2 v) (a.1 v),
    fun a => ⟨fun v _ => a v trivial, fun v _ => a v trivial⟩⟩
  have e : (⊤ : AddSubgroup (S → ℤ)) ≃ₗ[ℤ] S → ℤ := AddSubgroup.topEquiv.toIntLinearEquiv
  have := Module.Finite.equiv e.symm
  have := (submodule_finite_rank_le (le_top (a := (U Sᶜ).map o))).1
  have : Module.Finite ℤ ↥(U Sᶜ ⊓ o.ker) := by rwa [matrix_right_inverse, matrix_left_inverse]
  have := upper_half_plane_truncation (H := U Sᶜ) o
  have z : ((U Sᶜ).map o).relIndex ⊤ ≠ 0 := fun z => by
    obtain ⟨h, p, q⟩ := prod_pow_units F
    refine pow_ne_zero _ p ((AddSubgroup.index_range_nsmul (S → ℤ) h).symm.trans ((AddSubgroup.relIndex_top_right _).symm.trans
      (AddSubgroup.relIndex_eq_zero_of_le_left ?_ z)))
    rintro _ ⟨d, rfl⟩
    obtain ⟨x, a⟩ := q (.ofSupportFinite (fun v => if m : v ∈ S then d ⟨v, m⟩ else 0) (f.subset fun v m => by_contra fun n => m (dif_neg n)))
    exact ⟨x, fun v m => (DFunLike.congr_fun a v).trans ((Finsupp.smul_apply _ _ _).trans (smul_eq_zero_of_right h (dif_neg m))),
      funext fun v => (DFunLike.congr_fun a v.1).trans ((Finsupp.smul_apply _ _ _).trans (congrArg (h • ·) (a₂ := d v) (dif_pos v.2)))⟩
  refine ⟨this, by rw [← (quotient_ker_map_first (H := U Sᶜ) o).2, matrix_right_inverse, matrix_left_inverse, (equal_rank_of_submodule_rel_index_ne_zero le_top z).2, e.finrank_eq, finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card], fun k => ⟨?_, ?_⟩⟩
  · rw [← AddSubgroup.relIndex_top_right, rel_index_multiplicative_formula o le_top, top_inf_eq, matrix_right_inverse]
    exact mul_ne_zero (fun a => z (AddSubgroup.relIndex_eq_zero_of_le_left (AddSubgroup.map_mono le_sup_left)
      (AddSubgroup.relIndex_eq_zero_of_le_right le_top a))) fun a => product_inverse_in_S f k
        (AddSubgroup.relIndex_eq_zero_of_le_left (le_inf le_sup_right V_le_U) a)
  · have le := (inf_le_inf_left (U Sᶜ) (V_le_U (R := S) (k := k))).trans matrix_left_inverse.le
    have := (submodule_finite_rank_le le).1
    refine (equal_rank_of_submodule_rel_index_ne_zero le fun a => product_inverse_in_S f k (AddSubgroup.relIndex_eq_zero_of_le_right (matrix_left_inverse.ge.trans inf_le_right) ?_)).2
    rw [← AddSubgroup.inf_relIndex_right]
    exact AddSubgroup.relIndex_eq_zero_of_le_left (le_inf (inf_le_right.trans (matrix_left_inverse.ge.trans inf_le_left)) inf_le_left) a
theorem cayley_transform_cayley_transform_exponential (v : transcendental_witness F) : ∃ g ∈ U {v}, (∀ x ∈ U {v}, ∃ m : ℕ, x - m • g ∈ V {v} 0) ∧
    ∀ m : ℕ, m • g ∈ V {v} 0 ↔ v.asIdeal.absNorm - 1 ∣ m := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  obtain ⟨γ, h⟩ := IsCyclic.exists_monoid_generator (α := (𝓞 F ⧸ v.asIdeal)ˣ)
  obtain ⟨a, e⟩ := Ideal.Quotient.mk_surjective γ.1
  have n : a ∉ v.asIdeal := fun m => γ.ne_zero (e.symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))
  have z : a ≠ 0 := fun z => n (z ▸ zero_mem _)
  have g : iterate_zero_eq_id a z ∈ U {v} := fun _ q => q ▸ exists_gamma_beta_factorization.2 ((valuation_eq_one_iff_notMem v).2 n)
  have p : ∀ m : ℕ, u (m • iterate_zero_eq_id a z) = ring_int_embedding (a ^ m) := fun m => (unit_val_nsmul _ _).trans (map_pow ring_int_embedding a m).symm
  refine ⟨_, g, fun x q => ?_, fun m => ?_⟩
  · have q := exists_gamma_beta_factorization.1 (q v rfl)
    obtain ⟨b, r⟩ := exists_valuation_sub_lt_of_integer v q.le 1
    obtain ⟨m, s⟩ := h (Units.mk0 (Ideal.Quotient.mk _ b) fun c => (valuation_eq_one_iff_notMem v).1
      (((smul_linear_map v).map_eq_of_sub_lt (r.trans_eq q.symm)).trans q) (Ideal.Quotient.eq_zero_iff_mem.1 c))
    refine ⟨m, define_val_composition.2 fun _ t => ?_⟩
    rw [t, exists_gamma_beta_factorization.1 (nsmul_mem g m v rfl), mul_one, p, ← sub_sub_sub_cancel_left _ _ (ring_int_embedding b)]
    exact Valuation.map_sub_lt _ (p_adic_val.2 (by rw [map_pow, e, ← Units.val_pow_eq_pow_val]; exact (congrArg Units.val s).symm)) r
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← Nat.card_units, ← orderOf_eq_card_of_forall_mem_powers h,
      orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, ← e, ← map_pow]
    exact forall_eq.trans ((iff_of_eq (by rw [p, map_one]; rfl)).trans (p_adic_val (b := 1)))
theorem lift_zeros_mod_nilpotent (h : ∀ v ∈ R, smul_linear_map v l = 1) (a : x ∈ V R 0) (k : ℕ) : ∃ c, x - l • c ∈ V R k := by
  induction k with
  | zero => exact ⟨0, by rwa [smul_zero, sub_zero]⟩
  | succ k ih =>
    obtain ⟨c, b⟩ := ih
    have e : ∀ v ∈ R, smul_linear_map v (1 + (u (x - l • c) - 1) / l - 1) < exp (-(k : ℤ)) := fun v m => by
      rw [add_sub_cancel_left, map_div₀, h v m, div_one]; exact b v m
    have o := fun v m => v_invariant_under_proj _ ((e v m).trans_le (exists_weight_one k))
    by_cases z : 1 + (u (x - l • c) - 1) / l = 0
    · exact ⟨0, fun v m => absurd (o v m) (by rw [z, map_zero]; exact zero_ne_one)⟩
    refine ⟨c + mk _ z, ?_⟩
    rw [smul_add, ← sub_sub]
    refine define_val_composition.2 fun v m => ?_
    have p_adic_prime_nonzero := (Valuation.ne_zero_iff _).1 ((h v m).trans_ne one_ne_zero)
    rw [unit_val_nsmul, show u (mk _ z) = 1 + (u (x - l • c) - 1) / l from rfl, map_pow, o v m, one_pow, mul_one, Valuation.map_sub_swap]
    generalize hy : 1 + (u (x - l • c) - 1) / l = y at e o
    rw [show y ^ l - u (x - l • c) = (∑ j ∈ Finset.range l, y ^ j - l) * (y - 1) by
      rw [sub_mul, geom_sum_mul, ← hy]; field_simp; ring, map_mul, Nat.cast_succ, neg_add, exp_add]
    exact (mul_le_mul' (log2_color_count _ (o v m).le l) ((lt_mul_exp_iff_le (y := exp (-1)) exp_ne_zero).1
      ((e v m).trans_le ((exists_weight_one k).trans_eq (by rw [← exp_add]; rfl))))).trans_lt
      (mul_lt_mul_of_pos_right (e v m) exp_pos)

end almost_complex_lattice_automorphic.dense_subfield_structure_def
