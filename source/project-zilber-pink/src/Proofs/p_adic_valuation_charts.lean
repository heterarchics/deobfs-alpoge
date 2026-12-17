import Proofs.congruence_adic_completion
import Proofs.galois_fixed_field_lift
import Proofs.bruhat_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
open Matrix filtration_structure_filtration_weight_decomposition IsLocalRing
open frobenius_lift_framework (graded_structure)
section
variable {n l : ℕ} {H : graded_structure n l}
variable (H) in
structure bounded_chart_structure (c : ℕ) : Prop where
  two : ∀ {R : Type} [CommRing R], IsUnit (c.factorial : R) → IsUnit (2 : R)
  aut : ∀ {R : Type} [CommRing R] {Λ} {g : sq_matrix n R}, IsUnit (c.factorial : R) → g ∈ algebraic_group_decomposition.G H Λ ⊤ → weight_condition_and_lattice_diff H Λ g ∧ g⁻¹ ∈ algebraic_group_decomposition.G H Λ ⊤
  Z_satisfies_relation : ∀ {R : Type} [CommRing R] [IsLocalRing R] {Λ} {g : sq_matrix n R}, IsUnit (c.factorial : R) → weight_condition_and_lattice_diff H Λ g →
    algebraic_group_decomposition.comparison_condition (maximalIdeal R) g 1 → g ∈ algebraic_group_decomposition.G H Λ ⊤
  desc : ∀ {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (τ : R →+* S) {g : sq_matrix n R},
    IsUnit (c.factorial : R) → weight_condition_and_lattice_diff H ⊤ g → g.map τ ∈ algebraic_group_decomposition.G H ⊤ ⊤ → g ∈ algebraic_group_decomposition.G H ⊤ ⊤
theorem rho_commutes_with_smul (property_N : algebraic_group_decomposition.structural_axioms) (σ : algebraic_group_decomposition.Std H) : ∃ c, bounded_chart_structure H c := by
  obtain ⟨c, -, h⟩ := σ.parameterized_level_map
  obtain ⟨c', -, h'⟩ := property_N n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have triple_y_one_one_y_inv : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → algebraic_group_decomposition.base_change_data c' (⊤ : Subring R) := fun u =>
    (triple_y_one_one_y_inv u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : sq_matrix n R}, IsUnit ((c + c').factorial : R) → g ∈ algebraic_group_decomposition.G H Λ ⊤ →
      weight_condition_and_lattice_diff H Λ g ∧ g⁻¹ ∈ algebraic_group_decomposition.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.G_is_in_domain m, fun i j z => by_contra fun k => z (algebraic_group_decomposition.differential_order.G_subset m i j k)⟩,
    ((h _ u).1.G_has_inverses m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (bounded_det_F a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((action_inverse_id a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (map_weight_support_and_adic_conditions_3 a τ).1
  rw [algebraic_group_decomposition.K_equals_G_when_two_is_unit (h _ u').1.two] at q'
  rw [algebraic_group_decomposition.K_equals_G_when_two_is_unit t] at q
  obtain ⟨δ, ⟨d1, k, matrix_right_inverse, matrix_left_inverse⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', unit_shift_lemma, pair_four_eq_neg_2⟩, -⟩ := (q 1).1 (one_weight_support_and_adic_conditions (Λ := ⊤)).1
  have mp : ∀ {δ : sq_matrix n ℤ} {g k : sq_matrix n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, algebraic_group_decomposition.map_matrix_preserves_group τ t matrix_right_inverse, mp matrix_left_inverse⟩ ⟨d2, _, mul_mem (algebraic_group_decomposition.map_matrix_preserves_group τ t unit_shift_lemma) m, by
    rw [← mul_assoc, ← mp pair_four_eq_neg_2, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from regular_scalar_cancellation (triple_y_one_one_y_inv u).isRegular (by
    rw [matrix_left_inverse, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, pair_four_eq_neg_2, mul_assoc, mul_nonsing_inv_cancel_left _ _ (bounded_det_F (a1 u unit_shift_lemma).1)])]
  exact mul_mem (a1 u unit_shift_lemma).2 matrix_right_inverse
theorem factorial_is_unit_in_ring {A : Type} [CommRing A] {p c : ℕ} (hp : p.Prime) (l : c < p) (h : p_adic_complete_regular p A) : IsUnit (c.factorial : A) := by
  obtain ⟨s, t, st⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt l)).intCast (R := A)
  rw [Int.cast_natCast, Int.cast_natCast] at st
  exact isUnit_of_mul_isUnit_right (unit_of_one_minus_in_ideal h.2 (z := t * _) (by
    rw [← st, sub_add_cancel_right]; exact neg_mem (Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self _))))
end

variable {p m m' : ℕ} {e : Loc p} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : matrix_inverse_data e.s.N m R} {b : matrix_inverse_data e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : sq_matrix e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : sq_matrix e.s.N R}
theorem v_invariant_under_proj (s : e.w.V) : e.v.ν s ≤ 1 := (e.valuation_power_set_bound _).1 s.2
theorem divisibility_iff_padic_norm_bound : s ∣ t ↔ e.v.ν t ≤ e.v.ν s := ⟨fun ⟨u, h⟩ => h ▸ (map_mul e.v.ν s.1 u).trans_le
  (mul_le_of_le_one_right (e.v.ν.nonneg _) (v_invariant_under_proj u)), fun h => by
    obtain z | z := eq_or_ne s.1 0
    · rw [z, map_zero, e.v.ν.nonpos_iff] at h
      exact (show t = 0 from Subtype.ext h) ▸ dvd_zero s
    · exact ⟨⟨t / s, (e.valuation_power_set_bound _).2 (map_div₀ e.v.ν _ _ ▸ div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩,
        Subtype.ext (mul_div_cancel₀ _ z).symm⟩⟩
theorem valuation_power_decay (h : e.v.ν s < 1) (z : t ≠ 0) : ∃ k, Ideal.span {s} ^ k ≤ Ideal.span {t} :=
  (exists_pow_lt_of_lt_one (e.v.ν.pos fun u => z (Subtype.ext u)) h).imp fun k u => by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, divisibility_iff_padic_norm_bound]
    exact (map_pow e.v.ν s.1 k).trans_le u.le
theorem max_bound_bounded_arithmetic_instances_3_2 {ι : Type} [Finite ι] (s : e.w.V) (f : ι → e.w.V) : ∃ π, (π = s ∨ ∃ i, π = f i) ∧ π ∣ s ∧ ∀ i, π ∣ f i := by
  obtain ⟨o, h⟩ := Finite.exists_max fun o : Option ι => e.v.ν (o.elim s f : e.w.V)
  exact ⟨o.elim s f, o.casesOn (.inl rfl) fun i => .inr ⟨i, rfl⟩, divisibility_iff_padic_norm_bound.2 (h none), fun i => divisibility_iff_padic_norm_bound.2 (h (some i))⟩
include e in
theorem poly_q_is : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast e.v.hp.1.one_lt)
theorem units_map_uniformizer : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
theorem zeta_eval_pair : (p : e.w.V) ≠ 0 := fun h => e.v.hp.1.ne_zero (by exact_mod_cast h)
variable (e) in
def theta_function_properties_trace_identities_and_valuation_bounds (π : e.w.V) : Prop := e.v.ν π.1 ^ (p - 1) < (p : ℝ)⁻¹
theorem theta_function_properties_trace_identities_and_valuation_bounds.lower_tail_sup (h : theta_function_properties_trace_identities_and_valuation_bounds e π) : e.v.ν π < 1 := not_le.1 fun u => (h.trans (poly_q_is (e := e))).not_ge (one_le_pow₀ u)
theorem prime_gt_three_satisfies_power_condition (h3 : 3 < p) : theta_function_properties_trace_identities_and_valuation_bounds e p := by
  rw [theta_function_properties_trace_identities_and_valuation_bounds, units_map_uniformizer]
  exact pow_lt_self_of_lt_one₀ (by positivity) (poly_q_is (e := e)) (by omega)
variable (e) in
def good_element_with_ideal_power (π : e.w.V) (I : Ideal e.w.V) : Prop := theta_function_properties_trace_identities_and_valuation_bounds e π ∧ subspace_data_structure p I π ∧ ∃ k, I ^ k ≤ Ideal.span {π}
variable (e a) in
def T (x x' : R →+* e.w.V) (Y : sq_matrix e.s.N e.w.V) : Prop := ∃ π, theta_function_properties_trace_identities_and_valuation_bounds e π ∧ weight_decomposition_data e.H a (Ideal.span {π}) x x' Y
theorem good_element_with_ideal_power.bounded_of_succ (h : good_element_with_ideal_power e π I) (m : cell_lifting_data (Ideal.span {π}) x x') (y : weight_decomposition_data e.H a I x x' Y) : T e a x x' Y :=
  ⟨π, h.1, congruent_of_ideal_le y m h.2.2.choose_spec⟩
theorem good_element_with_ideal_power.up (h : good_element_with_ideal_power e π I) (d : π ∣ s) (y : weight_decomposition_data e.H a (Ideal.span {s}) x x' Y) : cell_lifting_data (Ideal.span {π}) x x' ∧ weight_decomposition_data e.H a I x x' Y :=
  have l := Ideal.span_singleton_le_span_singleton.2 d
  have l' := l.trans ((Ideal.span_singleton_le_iff_mem I).2 h.2.1.2.2.2.2.1)
  ⟨fun f => l (y.1 f), congruent_of_ideal_le y (fun f => l' (y.1 f)) ((pow_one _).trans_le l')⟩
theorem valuation_bound_from_congruence (h : e.v.ν π < 1) (m : cell_lifting_data (Ideal.span {π}) x x') (f : R) : e.v.ν (x' f - x f).1 < 1 :=
  (divisibility_iff_padic_norm_bound.1 (Ideal.mem_span_singleton.1 (m f))).trans_lt h
theorem T.lower_tail_sup (h : T e a x x' Y) (f : R) : e.v.ν (x' f - x f).1 < 1 := h.elim fun _ k => valuation_bound_from_congruence k.1.lower_tail_sup k.2.1 f
variable (e a b η Γ) in
def transfer_property_hensel_lift_isometry_admissibility : Prop := ∀ (A : Type) [CommRing A] I (π : A) x x' Y Y', subspace_data_structure p I π → cell_lifting_data (Ideal.span {π}) x x' → weight_decomposition_data e.H a I x x' Y →
  weight_decomposition_data e.H b I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
variable (p η) in
def ultrametric_bounded_ultrametric_germ_davenport : Prop := ∀ (A : Type) [CommRing A] I (π : A) (x : R →+* A) y, subspace_data_structure p I π → cell_lifting_data (Ideal.span {π}) (x.comp η) y →
  ∃ x', cell_lifting_data (Ideal.span {π}) x x' ∧ x'.comp η = y

variable (v : p_adic_complete_regular p e.w.V)
include v
theorem exists_compl_x (h : e.v.ν π < 1) (d : π ∣ p) : IsAdicComplete (Ideal.span {π}) e.w.V :=
  is_adic_complete_of_le_pow v.2 (Ideal.span_singleton_le_span_singleton.2 d) (valuation_power_decay h zeta_eval_pair).choose_spec
theorem existence_of_common_divisor (h3 : 3 < p) {ι : Type} [Finite ι] {f : ι → e.w.V} (h : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds e (f i)) :
    ∃ π I, good_element_with_ideal_power e π I ∧ (π = p ∨ ∃ i, π = f i) ∧ ∀ i, π ∣ f i := by
  obtain ⟨π, c, d, d'⟩ := max_bound_bounded_arithmetic_instances_3_2 p f
  have submatrix_2 : theta_function_properties_trace_identities_and_valuation_bounds e π := c.elim (· ▸ prime_gt_three_satisfies_power_condition h3) fun ⟨i, u⟩ => u ▸ h i
  have z : π ≠ 0 := ne_zero_of_dvd_ne_zero zeta_eval_pair d
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (show 0 < p - 1 by omega)
  have l1 : e.v.ν l ^ (p - 1) = (p : ℝ)⁻¹ := by rw [← map_pow, hl, e.v.hp.2]
  lift l to e.w.V using (e.valuation_power_set_bound l).2 (not_lt.1 fun u => (l1.trans_lt (poly_q_is (e := e))).not_ge (one_le_pow₀ u.le))
  replace hl : l ^ (p - 1) = p := Subtype.ext hl
  have choice_q_H_pi_bound : e.v.ν π < e.v.ν l := lt_of_pow_lt_pow_left₀ _ (e.v.ν.nonneg _) (submatrix_2.trans_eq l1.symm)
  obtain ⟨w, rfl⟩ := divisibility_iff_padic_norm_bound.2 choice_q_H_pi_bound.le
  have w_of_EE_identity : e.v.ν w < 1 := lt_of_mul_lt_mul_left (((map_mul e.v.ν l.1 w).symm.trans_lt choice_q_H_pi_bound).trans_eq (mul_one _).symm) (e.v.ν.nonneg _)
  have w_of_WEx_identity := (dvd_mul_left w l).trans d
  exact ⟨_, _, ⟨submatrix_2, teichm_ller_lift_condition e.v.hp.1 v.1 (.of_ne_zero z) (exists_compl_x v w_of_EE_identity w_of_WEx_identity) (Ideal.mem_span_singleton.2 w_of_WEx_identity)
    (Ideal.mem_span_singleton.2 (dvd_mul_left w l)) fun j u q => ⟨l ^ (j - (p - 1) * u) * w ^ j, Ideal.pow_le_pow_right (by omega)
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self w) j)), by
        rw [← hl, ← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' q, mul_pow]⟩, valuation_power_decay w_of_EE_identity z⟩, c, d'⟩
variable (K : hensel_lift_structure p e.H e.μ Λ)
include K
theorem T.product_sum_eval {y y' : R' →+* e.w.V} (h : T e a x x' Y) (k : T e b y y' Y') : ∃ π I, good_element_with_ideal_power e π I ∧
    (cell_lifting_data (Ideal.span {π}) x x' ∧ weight_decomposition_data e.H a I x x' Y) ∧ cell_lifting_data (Ideal.span {π}) y y' ∧ weight_decomposition_data e.H b I y y' Y' := by
  obtain ⟨s, s1, s2⟩ := h
  obtain ⟨t, t1, t2⟩ := k
  obtain ⟨π, I, u, -, d⟩ := existence_of_common_divisor v K.hp.2 (f := fun i => cond i s t) (Bool.forall_bool.2 ⟨t1, s1⟩)
  exact ⟨π, I, u, u.up (d true) s2, u.up (d false) t2⟩
theorem T.teichmuller_downward (o : b.base_change_data p e.H e.μ Λ) (N : transfer_property_hensel_lift_isometry_admissibility e a b η Γ) (h : T e a x x' Y) :
    ∃ Y', T e b (x.comp η) (x'.comp η) Y' ∧ Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.product_sum_eval v K h
  obtain ⟨Y', y', -⟩ := (K.ty _ _ b o _ I π (x.comp η) (x'.comp η) u.2.1 fun f => m (η f)).1
  exact ⟨Y', u.bounded_of_succ (fun f => m (η f)) y', N _ I π x x' Y Y' u.2.1 m y y'⟩
variable (o : a.base_change_data p e.H e.μ Λ)
include o
theorem T.up (N : transfer_property_hensel_lift_isometry_admissibility e a b η Γ) (U : ultrametric_bounded_ultrametric_germ_davenport p η) {y} (h : T e b y (x.comp η) Y') :
    ∃ x' Y, x'.comp η = y ∧ T e a x' x Y ∧ Y' * Γ.map x' = Γ.map x * Y := by
  obtain ⟨π, I, u, ⟨m, y'⟩, -⟩ := h.product_sum_eval v K h
  obtain ⟨x', m', rfl⟩ := U _ I π x y u.2.1 (congruent_symm m)
  obtain ⟨Y, y, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (congruent_symm m')).1
  exact ⟨x', Y, rfl, u.bounded_of_succ (congruent_symm m') y, N _ I π _ _ Y Y' u.2.1 (congruent_symm m') y y'⟩
theorem T.identity_2 (x : R →+* e.w.V) : T e a x x 1 := ⟨p, prime_gt_three_satisfies_power_condition K.hp.2, K.one_2 o (teichmuller_lift_p_odd_prime K.hp.1 K.hp.2 v) x⟩
theorem T.gamma_in_level3_implies_L_property (h : T e a x x' Y) : weight_condition_and_lattice_diff e.H Λ Y ∧ algebraic_group_decomposition.comparison_condition (maximalIdeal _) Y 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.product_sum_eval v K h
  obtain ⟨c, d, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y
  exact ⟨c, fun i j => (e.w.V.valuation_lt_one_iff _).2 (e.lower_tail_sup.2 ((divisibility_iff_padic_norm_bound.1 (Ideal.mem_span_singleton.1 (d i j))).trans_lt u.1.lower_tail_sup))⟩
theorem T.is_lift_unique (h : T e a x x' Y) (k : T e a x x' Y') : Y = Y' :=
  let ⟨π, I, u, ⟨m, y⟩, _, y'⟩ := h.product_sum_eval v K k
  (K.ty _ _ a o _ I π _ _ u.2.1 m).1.unique y y'
theorem T.trans (h : T e a x x' Y) (k : T e a x' x'' Y') : T e a x x'' (Y' * Y) :=
  let ⟨π, I, u, ⟨m, y⟩, m', y'⟩ := h.product_sum_eval v K k
  u.bounded_of_succ (congruent_trans m m') (((K.ty _ _ a o _ I π _ _ u.2.1 m).2 Y y).2.2.2 _ _ m' y')
theorem T.symm (h : T e a x x' Y) : T e a x' x Y⁻¹ := by
  obtain ⟨π, I, u, ⟨m, -⟩, -⟩ := h.product_sum_eval v K h
  obtain ⟨Z, z, -⟩ := (K.ty _ _ a o _ I π _ _ u.2.1 (congruent_symm m)).1
  have z := u.bounded_of_succ (congruent_symm m) z
  rwa [inv_eq_left_inv ((h.trans v K o z).is_lift_unique v K o (.identity_2 v K o x))]
theorem T.semitriviality_mod_p (h : T e a x x' Y) (f : strict_weight_vanishing e.H e.μ Y) : x = x' ∧ Y = 1 := by
  obtain ⟨π, I, u, ⟨m, y⟩, -⟩ := h.product_sum_eval v K h
  obtain rfl := K.semitriviality_mod_p o u.2.1 m y f
  exact ⟨rfl, h.is_lift_unique v K o (.identity_2 v K o x)⟩
theorem T.gl_int_to_matrix_R (x : R →+* e.w.V) {Z : vec_2 e.s.N ℂ} (z : main_arithmetic_geometry_results e.H e.μ Λ Z) (h : ∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) :
    ∃ x' Y π I, good_element_with_ideal_power e π I ∧ (π = p ∨ ∃ i, π.1 = Z i) ∧ cell_lifting_data (Ideal.span {π}) x x' ∧ T e a x x' Y ∧
      strict_weight_vanishing e.H e.μ (Y.map e.w.V.subtype * ex e.H Z) := by
  obtain ⟨π, I, u, c, d⟩ := existence_of_common_divisor v K.hp.2 (f := fun i => ⟨Z i, (e.valuation_power_set_bound _).2 (not_lt.1 fun u =>
    ((h i).trans (poly_q_is (e := e))).not_ge (one_le_pow₀ u.le))⟩) h
  choose W hW using d
  obtain rfl : Z = e.w.V.subtype ∘ (π • W) := funext fun i => congrArg Subtype.val (hW i)
  obtain ⟨x', ⟨m, Y, y, f⟩, -⟩ := (K.gl_int_to_matrix_R _ _ a o _ I π x u.2.1).1 W fun i n => z i fun k =>
    mul_ne_zero u.2.1.2.1.ne_zero n (Subtype.ext k)
  have := quotient_ker_map_first f e.w.V.subtype
  rw [Matrix.map_mul, (K.h_mu_property _ _ v.2 (Ideal.mem_span_singleton_self _)).ex_base_change] at this
  exact ⟨x', Y, π, I, u, c.imp_right (·.imp fun _ => congrArg Subtype.val), m, u.bounded_of_succ m y, this⟩
theorem inj {b : matrix_inverse_data e.s.N m R'} (o' : b.base_change_data p e.H e.μ Λ) (U : ultrametric_bounded_ultrametric_germ_davenport p η) (h : e.v.ν π < 1) (d : π ∣ p) (c : cell_lifting_data (Ideal.span {π}) x x')
    (z : x.comp η = x'.comp η) : x = x' := by
  have mp := Ideal.mem_span_singleton_self (p : e.w.V)
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ J : sq_matrix m e.w.V, ∀ j i, J j i = x (a.d i (η (b.t j))) := ⟨of _, fun _ _ => rfl⟩
  have : ∀ k, ∃ w, ∀ j, (p : e.w.V) ∣ (J *ᵥ w) j - (1 : sq_matrix m e.w.V) j k := fun k => by
    obtain ⟨y, ⟨one_le_y_x, y2⟩, -⟩ := o'.etale_and_subring _ _ v.2 mp (x.comp η) (fun j => x.comp η (b.t j) + p * (1 : sq_matrix m e.w.V) j k) fun j => by
      rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ mp
    obtain ⟨u, u1, rfl⟩ := U _ _ _ x y (teichmuller_lift_p_odd_prime K.hp.1 K.hp.2 v) one_le_y_x
    have q := fun i => Ideal.mem_span_singleton.1 (u1 (a.t i))
    have := box_projection_property o mp u1 (Ideal.span_singleton_pow _ 2).le q
    choose w hw using q
    refine ⟨w, fun j => dvd_sub_comm.1 ((mul_dvd_mul_iff_left zeta_eval_pair).1 ?_)⟩
    convert sq (p : e.w.V) ▸ this (η (b.t j)) using 1
    rw [show u (η (b.t j)) = _ from y2 j, RingHom.comp_apply, add_sub_add_left_eq_sub, mul_sub]
    simp only [hw, ← left_kernel_of_one_minus_eps, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  choose w hw using this
  have u : IsUnit J.det := isUnit_of_mul_isUnit_left (det_mul J (of w)ᵀ ▸ unit_of_one_minus_in_ideal v.2 (z := (J * (of w)ᵀ).det) (Ideal.Quotient.eq.1 (by
    rw [RingHom.map_det, show (Ideal.Quotient.mk _).mapMatrix (J * (of w)ᵀ) = (Ideal.Quotient.mk _).mapMatrix 1 from
      Matrix.ext fun j k => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hw k j)), map_one, det_one, map_one])))
  have m' := Ideal.mem_span_singleton.2 d
  obtain ⟨s, s1, -, s2⟩ := max_bound_bounded_arithmetic_instances_3_2 0 fun i => x' (a.t i) - x (a.t i)
  obtain rfl | s0 := eq_or_ne s 0
  · exact (o.etale_and_subring _ _ (exists_compl_x v h d) m' x (fun i => x (a.t i)) fun i => reflexivity_of_relation x _).unique ⟨reflexivity_of_relation x, fun _ => rfl⟩
      ⟨c, fun i => sub_eq_zero.1 (zero_dvd_iff.1 (s2 i))⟩
  obtain ⟨i, hi⟩ := s1.resolve_left s0
  have q : ∀ j, s ^ 2 ∣ (J *ᵥ fun i => x' (a.t i) - x (a.t i)) j := fun j => by
    have := box_projection_property o m' c (valuation_power_decay h (pow_ne_zero 2 s0)).choose_spec s2 (η (b.t j))
    rw [show x' (η (b.t j)) = x (η (b.t j)) from (DFunLike.congr_fun z _).symm, sub_add_cancel_left, dvd_neg] at this
    simpa only [mulVec, dotProduct, left_kernel_of_one_minus_eps] using this
  have : s ^ 2 ∣ (J⁻¹ *ᵥ J *ᵥ fun i => x' (a.t i) - x (a.t i)) i := by
    rw [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => (q j).mul_left _
  rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec, ← hi, sq] at this
  have := divisibility_iff_padic_norm_bound.1 ((mul_dvd_mul_iff_left s0).1 (this.trans (mul_one s).symm.dvd))
  exact ((hi ▸ valuation_bound_from_congruence h c _ :).not_ge ((map_one e.v.ν).ge.trans this)).elim

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.modulus_exponent_shifted
