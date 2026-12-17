import Proofs.weil_represented_lattice
import Proofs.theta_function_identities_2
import Proofs.nsmul_subgroup_lattice_extremum
import Proofs.gaussian_dual_basis

section

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open Matrix MvPolynomial
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : rational_pair_type (Fin g) → k}

theorem quadratic_form_shift_lattice (h : weil_representation_structure r e θ) {m : ℕ} (m0 : m ≠ 0)
    (a : rational_pair_type (Fin g)) {l} (hl : l ∈ integer_lattice_subgroup (Fin g)) :
    weil_summand m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + rational_symplectic_form a l)) • weil_summand m e θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * lattice_symplectic_bilinear_form _ (scale_lattice_point_rat b) l = z := by
    obtain ⟨w, rfl⟩ := mem_lattice_iff_mk.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, scalar_mul_eq_mk m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← lattice_form_coerces_to_bilinear, rational_symplectic_form, mk_lattice_elem, dotProduct]⟩
  rw [Pi.smul_apply, weil_summand, weil_summand, smul_add, add_right_comm,
    h.almost_everywhere_main_result _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)),
      ← e_two_mul_int_eq_one_gaussian_sum_identities h z, ← h.add,
    ← hz]
  congr 2
  simp only [lattice_form_coerces_to_bilinear, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

private theorem bilinear_product_scaling {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : weighted_homogeneous_polynomial_law_differentiable_lattice_structure r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, weighted_homogeneous_eval_scaling_gaussian_sum_identities h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev integers_as_addsubgroup_gaussian_sum_identities : AddSubgroup ℚ := AddSubgroup.zmultiples 1

private theorem mem_integers_iff_int {t : ℚ} : t ∈ integers_as_addsubgroup_gaussian_sum_identities ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

private theorem mem_lattice_iff_components_integer_gaussian_sum_identities {a : rational_pair_type (Fin g)} :
    a ∈ integer_lattice_subgroup (Fin g) ↔ (∀ i, a.1 i ∈ integers_as_addsubgroup_gaussian_sum_identities) ∧ ∀ i, a.2 i ∈ integers_as_addsubgroup_gaussian_sum_identities := by
  simp only [integer_lattice_subgroup, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

private theorem dot_product_integers_closed {u v : Fin g → ℚ} (hu : ∀ i,
    u i ∈ integers_as_addsubgroup_gaussian_sum_identities) (boolean_component_weight : ∀ i,
    v i ∈ integers_as_addsubgroup_gaussian_sum_identities) : u ⬝ᵥ v ∈ integers_as_addsubgroup_gaussian_sum_identities :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := mem_integers_iff_int.1 (hu i)
    obtain ⟨y, hy⟩ := mem_integers_iff_int.1 (boolean_component_weight i)
    exact mem_integers_iff_int.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

private theorem bilinear_form_lattice_integers {a b : rational_pair_type (Fin g)} (ha : a ∈ integer_lattice_subgroup
    (Fin g))
    (hb : b ∈ integer_lattice_subgroup (Fin g)) : rational_symplectic_form a b ∈ integers_as_addsubgroup_gaussian_sum_identities :=
  sub_mem (dot_product_integers_closed (mem_lattice_iff_components_integer_gaussian_sum_identities.1 ha).1
    (mem_lattice_iff_components_integer_gaussian_sum_identities.1 hb).2) (dot_product_integers_closed
    (mem_lattice_iff_components_integer_gaussian_sum_identities.1 ha).2 (mem_lattice_iff_components_integer_gaussian_sum_identities.1 hb).1)

private theorem lattice_membership_via_bilinear_integrality {a : rational_pair_type (Fin g)} (h : ∀ w ∈ integer_lattice_subgroup
    (Fin g), rational_symplectic_form w a ∈ integers_as_addsubgroup_gaussian_sum_identities) : a ∈ integer_lattice_subgroup (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ integers_as_addsubgroup_gaussian_sum_identities := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine mem_lattice_iff_components_integer_gaussian_sum_identities.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [rational_symplectic_form] using h (0, Pi.single i 1) (mem_lattice_iff_components_integer_gaussian_sum_identities.2 ⟨fun _ =>
      zero_mem _, s i⟩)
  · simpa [rational_symplectic_form] using h (Pi.single i 1, 0) (mem_lattice_iff_components_integer_gaussian_sum_identities.2 ⟨s i, fun _ =>
      zero_mem _⟩)

private theorem bilinear_form_smul_left_gaussian_sum_identities_3 (t : ℚ) (a b : rational_pair_type (Fin g)) :
    rational_symplectic_form (t • a) b = t * rational_symplectic_form a b := by
  simp [rational_symplectic_form, mul_sub]

private theorem bilinear_form_smul_right_gaussian_sum_identities_3 (t : ℚ) (a b : rational_pair_type (Fin g)) :
    rational_symplectic_form a (t • b) = t * rational_symplectic_form a b := by
  simp [rational_symplectic_form, mul_sub]

private theorem bilinear_form_add_left_gaussian_sum_identities_3 (a a' b : rational_pair_type (Fin g)) :
    rational_symplectic_form (a + a') b = rational_symplectic_form a b + rational_symplectic_form a' b := by
  simp only [rational_symplectic_form, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

private theorem bilinear_form_antisymmetric_gaussian_sum_identities_3 (a b : rational_pair_type (Fin g)) :
    rational_symplectic_form a b = -rational_symplectic_form b a := by
  simp only [rational_symplectic_form, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

private theorem bilinear_form_zero_at_zero_gaussian_sum_identities (b : rational_pair_type (Fin g)) : rational_symplectic_form 0 b = 0 := by
  simp [rational_symplectic_form]

private theorem exists_preimage_under_smul {M : ℕ} (hM : M ≠ 0) {u : rational_pair_type (Fin g)}
    (hu : M • u ∈ integer_lattice_subgroup (Fin g)) :
    ∃ b : pair_of_fin_functions (Fin g) M, u - scale_lattice_point_rat b ∈ integer_lattice_subgroup (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ integers_as_addsubgroup_gaussian_sum_identities → ∃ j : Fin M, t - (j : ℚ) / M ∈ integers_as_addsubgroup_gaussian_sum_identities :=
    fun t ht => by
    obtain ⟨z, hz⟩ := mem_integers_iff_int.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, mem_integers_iff_int.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((mem_lattice_iff_components_integer_gaussian_sum_identities.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((mem_lattice_iff_components_integer_gaussian_sum_identities.1 hu).2 i)
  exact ⟨(b₁, b₂), mem_lattice_iff_components_integer_gaussian_sum_identities.2 ⟨h₁, h₂⟩⟩

section
variable (h : weil_representation_structure r e θ)
include h

private theorem e_at_zero_eq_one : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

private theorem e_mul_neg_eq_one_gaussian_sum_identities (t : ℚ) : e t * e (-t) = 1 := by
  rw [← h.add, add_neg_cancel, e_at_zero_eq_one h]

private theorem e_never_zero_gaussian_sum_identities_3 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one (e_mul_neg_eq_one_gaussian_sum_identities h t)

private theorem e_nat_mul_pow_gaussian_sum_identities (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [e_at_zero_eq_one h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

private theorem e_int_mul_eq_one_iff_gaussian_sum_identities (z : ℤ) (t : ℚ) :
    e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← e_nat_mul_pow_gaussian_sum_identities h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := e_mul_neg_eq_one_gaussian_sum_identities h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

private theorem e_two_mul_eq_one_on_set {t : ℚ} (ht : t ∈ integers_as_addsubgroup_gaussian_sum_identities) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := mem_integers_iff_int.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, e_int_mul_eq_one_iff_gaussian_sum_identities h, this, one_pow]

private theorem halving_membership_in_special_set (he : all_m_th_roots_are_primitive e) {m : ℕ}
    (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ integers_as_addsubgroup_gaussian_sum_identities)
    (h₁ : e (2 * t) = 1) : t ∈ integers_as_addsubgroup_gaussian_sum_identities := by
  obtain ⟨z, hz⟩ := mem_integers_iff_int.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by
    rw [hz]; field_simp, e_int_mul_eq_one_iff_gaussian_sum_identities h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact mem_integers_iff_int.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

private theorem lattice_membership_from_quadratic_condition (h₀ : (r : k) ≠ 0)
    (hs : theta_nonvanishing_gaussian_sum_identities r θ) (he : all_m_th_roots_are_primitive e) {a : rational_pair_type (Fin g)}
    (ha : r • a ∈ integer_lattice_subgroup (Fin g)) {c : k}
      (hc : weil_summand (r ^ 2) e θ a = c • weil_summand (r ^ 2) e θ 0) :
    a ∈ integer_lattice_subgroup (Fin g) := by
  have poly_f : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 poly_f
  have hl : r ^ 2 • a ∈ integer_lattice_subgroup (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ integer_lattice_subgroup (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * rational_symplectic_form u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, exponential_size_bound, product_le_exponential⟩ := hs u
    obtain ⟨b, hb⟩ := exists_preimage_under_smul (pow_ne_zero 2 poly_f) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem exponential_size_bound r))
    have p1 := h.almost_everywhere_main_result (scale_lattice_point_rat b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (scale_lattice_point_rat b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ product_le_exponential)
    have two_pow_le_ack_three := congrFun hc b
    simp only [weil_summand, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at two_pow_le_ack_three
    rw [add_comm, h.almost_everywhere_main_result _ _ hl, bilinear_form_antisymmetric_gaussian_sum_identities_3 _ 0, bilinear_form_zero_at_zero_gaussian_sum_identities, neg_zero,
      e_at_zero_eq_one h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at two_pow_le_ack_three
    have pow_four_le_two_pow : rational_symplectic_form β (r ^ 2 • a) ∈ integers_as_addsubgroup_gaussian_sum_identities := by
      have := bilinear_form_lattice_integers exponential_size_bound ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, bilinear_form_smul_left_gaussian_sum_identities_3, ← bilinear_form_smul_right_gaussian_sum_identities_3,
        Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have primrec2_const_second := e_two_mul_eq_one_on_set h (sub_mem (bilinear_form_lattice_integers hb hl) pow_four_le_two_pow)
    have hecke_Hv_satisfies_condition : rational_symplectic_form u (r ^ 2 • a) = rational_symplectic_form (scale_lattice_point_rat b) (r ^ 2 • a) +
        (rational_symplectic_form (u + β - scale_lattice_point_rat b) (r ^ 2 • a) - rational_symplectic_form β
          (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← bilinear_form_add_left_gaussian_sum_identities_3, add_sub_cancel, bilinear_form_add_left_gaussian_sum_identities_3,
        add_sub_cancel_right]
    rw [hecke_Hv_satisfies_condition, mul_add, h.add, primrec2_const_second, mul_one, ← two_pow_le_ack_three, h.add, two_mul, h.add]
    ring
  have drop_first_var_aeval := key 0 (by simp)
  rw [bilinear_form_zero_at_zero_gaussian_sum_identities, mul_zero, e_at_zero_eq_one h, mul_one] at drop_first_var_aeval
  refine lattice_membership_via_bilinear_integrality fun w hw =>
    halving_membership_in_special_set h he h₀ ?_ ?_
  · rw [← bilinear_form_smul_right_gaussian_sum_identities_3, Nat.cast_smul_eq_nsmul]
    exact bilinear_form_lattice_integers hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← drop_first_var_aeval, mul_eq_left₀ (e_never_zero_gaussian_sum_identities_3 h _), bilinear_form_smul_left_gaussian_sum_identities_3,
      ← Nat.cast_smul_eq_nsmul ℚ, bilinear_form_smul_right_gaussian_sum_identities_3, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem proportional_shift_preservation {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : weighted_homogeneous_polynomial_law_differentiable_lattice_structure r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, bilinear_product_scaling h e]
  ring

theorem lattice_membership_with_prime_r (h : weil_representation_structure r e θ) (hr : r.Prime)
    (h₀ : (r : k) ≠ 0) (hs : theta_nonvanishing_gaussian_sum_identities r θ) (he : all_m_th_roots_are_primitive e)
    {a : rational_pair_type (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ integer_lattice_subgroup (Fin g))
      {c : k}
    (hc : weil_summand (r ^ 2) e θ a = c • weil_summand (r ^ 2) e θ 0) :
      a ∈ integer_lattice_subgroup (Fin g) := by
  have L := rank_r_squared_property_field h hr.two_le h₀ hs
  have almost_everywhere_main_result := fun a l hl => quadratic_form_shift_lattice h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => lattice_membership_from_quadratic_condition h h₀ hs he
    (a := a) ha (c := c) hc
  generalize weil_summand (r ^ 2) e θ = x at L almost_everywhere_main_result st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => proportional_shift_preservation L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := bilinear_product_scaling L (hC y) z i j
    rw [add_assoc, add_sub_assoc, hC, hC] at this
    refine mul_right_cancel₀ (mul_ne_zero hi hj) (Eq.trans ?_ this)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ad : ∀ y z, C (y + z) * C 0 = C y * C z := fun y z => by
    have e1 : (1 / 2 : ℚ) • (y + z) + (1 / 2 : ℚ) • (y + z) = y + z := by
      rw [← add_smul, add_halves, one_smul]
    generalize (1 / 2 : ℚ) • (y + z) = w at e1
    have ceiling_quotient_formula := q w w
    have degree_formula_local_embedding_approximation := q w (y - w)
    rw [e1, sub_self] at ceiling_quotient_formula
    rw [add_sub_cancel, show w - (y - w) = z by rw [sub_sub_eq_add_sub, e1, add_sub_cancel_left]]
      at degree_formula_local_embedding_approximation
    rw [ceiling_quotient_formula, degree_formula_local_embedding_approximation]
  have z0 := C0 0
  have it : ∀ n : ℕ, ∃ K : k, ∀ y, x (y + n • a) = (K * (C y / C 0) ^ n) • x y := fun n => by
    induction n with
    | zero => exact ⟨1, fun y => by simp⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K * C (n • a), fun y => ?_⟩
      rw [succ_nsmul, ← add_assoc, add_comm _ a, hC, hK, smul_smul, eq_div_of_mul_eq z0 (ad y _)]
      congr 1
      ring
  have power_2 : ∀ y, ∀ n : ℕ, C (n • y) / C 0 = (C y / C 0) ^ n := fun y n => by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      rw [succ_nsmul, eq_div_of_mul_eq z0 (ad _ y), pow_succ, ← ih]
      ring
  obtain ⟨K, hK⟩ := it m
  have K1 := inj 0 _ _ ((hK 0).symm.trans (almost_everywhere_main_result 0 _ ha))
  rw [div_self z0, one_pow, mul_one, bilinear_form_zero_at_zero_gaussian_sum_identities, add_zero] at K1
  have four : r ^ 4 • a ∈ integer_lattice_subgroup (Fin g) :=
    lattice_membership_via_bilinear_integrality fun l hl => halving_membership_in_special_set h he hm (by
    rw [← bilinear_form_smul_right_gaussian_sum_identities_3, Nat.cast_smul_eq_nsmul, smul_comm]
    exact bilinear_form_lattice_integers hl (nsmul_mem ha _)) (by
    have ceiling_quotient_formula := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (almost_everywhere_main_result _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (e_never_zero_gaussian_sum_identities_3 h _), ← power_2,
      ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, bilinear_form_smul_left_gaussian_sum_identities_3, ← Nat.cast_smul_eq_nsmul ℚ,
        bilinear_form_smul_right_gaussian_sum_identities_3, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at ceiling_quotient_formula
    have degree_formula_local_embedding_approximation := almost_everywhere_main_result a l hl
    have unit_shift_lemma := almost_everywhere_main_result 0 l hl
    have pair_four_eq_neg_2 := hC 0
    rw [add_zero] at pair_four_eq_neg_2
    rw [zero_add, bilinear_form_zero_at_zero_gaussian_sum_identities, add_zero] at unit_shift_lemma
    rw [hC, unit_shift_lemma, pair_four_eq_neg_2, smul_smul, smul_smul, ceiling_quotient_formula, mul_add, h.add, bilinear_form_antisymmetric_gaussian_sum_identities_3 a] at degree_formula_local_embedding_approximation
    have pair_five_eq_inv : e ((r ^ 2 : ℕ) ^ 2 * rational_symplectic_form l a) = e ((r ^ 2 : ℕ) ^ 2 * -rational_symplectic_form l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (e_never_zero_gaussian_sum_identities_3 h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ degree_formula_local_embedding_approximation)
    have bounded_isotropic_set_cardinality := e_mul_neg_eq_one_gaussian_sum_identities h ((r ^ 2 : ℕ) ^ 2 * rational_symplectic_form l a)
    rw [← mul_neg, ← pair_five_eq_inv, ← h.add] at bounded_isotropic_set_cardinality
    rw [← bounded_isotropic_set_cardinality, ← Nat.cast_smul_eq_nsmul ℚ, bilinear_form_smul_right_gaussian_sum_identities_3]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ integer_lattice_subgroup (Fin g) → a ∈ integer_lattice_subgroup (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

section
open multivariate_polynomial_homogeneous.proper_integral_group_scheme multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_automorphisms_alg_closure} {e : alg_closure_Q →+* ℂ} {B : proper_integral_group_object_etale_derivations_galois_spectrum M}
    {w : B.X ⟶ B.X}
  {j : phase_space_pair (Fin g) →+ additive_monoid_hom_to_obj B (e.comp (algebraMap M alg_closure_Q))} {σ : RingAut ℂ}

theorem lattice_membership_field_version {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : rational_pair_type (Fin g) → k} (h : weil_representation_structure r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : theta_nonvanishing_gaussian_sum_identities r θ) (he : all_m_th_roots_are_primitive E)
      {a : rational_pair_type (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ integer_lattice_subgroup _) {c : k}
    (hc : weil_summand (r ^ 2) E θ a = c • weil_summand (r ^ 2) E θ 0) : a ∈ integer_lattice_subgroup _ :=
  lattice_membership_with_prime_r h hr h₀ hs he hm ha hc

end multivariate_polynomial_homogeneous.gaussian_sum_identities

end

end

section

section
open multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
open Matrix Module

noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : rational_pair_type n →
    k}

theorem quadratic_form_shift_by_lattice_element (h : weil_representation_structure 2 E θ) (a : rational_pair_type n) {l}
    (hl : l ∈ integer_lattice_subgroup n) :
    weil_summand 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + rational_symplectic_form a l)) • weil_summand 4 E θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * lattice_symplectic_bilinear_form _ (scale_lattice_point_rat b) l = z := by
    obtain ⟨w, rfl⟩ := mem_lattice_iff_mk.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul,
      scalar_mul_eq_mk four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← lattice_form_coerces_to_bilinear, rational_symplectic_form, mk_lattice_elem, dotProduct]⟩
  rw [Pi.smul_apply, weil_summand, weil_summand, smul_add, add_right_comm,
    h.almost_everywhere_main_result _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)),
      ← e_two_mul_int_eq_one_gaussian_sum_identities h z, ← h.add,
    ← hz]
  congr 2
  simp only [lattice_form_coerces_to_bilinear, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem exists_nonzero_scalar_in_lattice (a : rational_pair_type n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ integer_lattice_subgroup n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _),
      integer_valued_iff_components_integer.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {e : alg_closure_Q →+* ℂ} {ε : ℚ → alg_closure_Q}

theorem galois_equiv_quadratic_form_ratio {n : Type} [Fintype n] [DecidableEq n]
    {L : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField L] (Y : shimura_data_gaussian_sum_identities L e ε n) {τ : field_fixing_subgroup L}
    (f : fixed_by_scalar_annihilator_gaussian_sum_identities Y.Φ τ (2 * 4 ^ 2)) {a a' : rational_pair_type n} (u : Y.Φ τ a = a') :
    ∃ c : alg_closure_Q, ∀ b, τ.1 (weil_summand 4 ε Y.θ a b) = c * weil_summand 4 ε Y.θ a' b := by
  have h := Y.volume_bound_measure.left_mult_conjugation 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := exists_nonzero_scalar_in_lattice a
  obtain ⟨U, u₁, sum_problem_instance_parameters, u₃⟩ := existence_of_unipotent_decomposition Y.volume_bound_measure τ (N := 2 * 4 ^ 2 * m) (by
    positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ integer_lattice_subgroup n :=
    divisor_preserves_torsion_gaussian_sum_identities (dvd_mul_left _ _) hm
  have w := quadratic_form_shift_by_lattice_element h a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((sum_problem_instance_parameters a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := scalar_mul_mem_sublattice four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := linear_map_shift_with_norm_condition h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • scale_lattice_point_rat b ∈ integer_lattice_subgroup n :=
    divisor_preserves_torsion_gaussian_sum_identities ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ integer_lattice_subgroup n :=
    smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [weil_summand, weil_summand, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.almost_everywhere_main_result _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (ε (rational_symplectic_form (scale_lattice_point_rat b) _)), ← y₃, ← h.add]
  congr 2
  simp only [lattice_form_coerces_to_bilinear, map_add, LinearMap.add_apply]
  linear_combination pairing_is_antisymmetric y (4 • U a)

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

section
open multivariate_polynomial_homogeneous.differentiable_lattice_structure
open Matrix Polynomial
noncomputable section
namespace multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : rational_pair_type (Fin g) → k}
  {φ : AddMonoid.End (rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g))} (h : theta_function_product_identity E θ)
    (t : (2 : k) ≠ 0) (s : theta_nonvanishing_gaussian_sum_identities 2 θ) (r : all_m_th_roots_are_primitive E)
include h t s r

theorem quotient_eq_of_scalar_torsor_condition (z : (N : k) ≠ 0) {b b' : rational_pair_type (Fin g)}
    (o : N • ((b : rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g)) - b') = 0) {c : k}
    (e : weil_summand 4 E θ b = c • weil_summand 4 E θ b') :
      (b : rational_pair_type (Fin g) ⧸ integer_lattice_subgroup (Fin g)) = b' := by
  obtain ⟨d, e⟩ :=
    proportional_shift_preservation (rank_r_squared_property_field h.left_mult_conjugation le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (lattice_membership_field_version h.left_mult_conjugation Nat.prime_two t s
    r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end multivariate_polynomial_homogeneous.gaussian_sum_identities.multivariate_ideal_membership

end

end

end
