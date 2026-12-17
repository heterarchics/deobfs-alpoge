import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.bihomogeneous_eval_scaling
import Proofs.theta_covariance_vectors
import Proofs.teichmuller_polarization

namespace group_action_lifting.T.lattice_bilinear_pairing

open Matrix MvPolynomial ring_automorphism_lifting.K vanishing_ideal_cone_geometry
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : pair_of_rational_vectors (Fin g) → k}

open antisymmetric_bilinear_lattice in
theorem gaussian_sum_shift_formula_lattice_bilinear_pairing (h : theta_function_axiomatization r e θ) {m : ℕ} (m0 : m ≠ 0) (a : pair_of_rational_vectors (Fin g)) {l} (hl : l ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) :
    theta_term_vanishing_ideal_cone_geometry m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + cross_term_matrix a l)) • theta_term_vanishing_ideal_cone_geometry m e θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * antisymmetric_bilinear_form _ (project_to_tail b) l = z := by
    obtain ⟨w, rfl⟩ := membership_via_pair_embedding.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, scalar_mul_via_pair_embedding m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← bilinear_form_equals_definition, cross_term_matrix, pair_to_vector_embedding, dotProduct]⟩
  rw [Pi.smul_apply, theta_term_vanishing_ideal_cone_geometry, theta_term_vanishing_ideal_cone_geometry, smul_add, add_right_comm, h.affine_transform _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)), ← e_two_mul_eq_one_of_mem h z, ← h.add,
    ← hz]
  congr 2
  simp only [bilinear_form_equals_definition, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem scaled_function_product_identity {T I : Type} [AddCommGroup T] {x : T → I → k} (h : weighted_homogeneous_polynomial_law_theta_function_analytic_lattice r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, bighomogeneous_eval_scaling.loc_scale h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev integers_as_addsubgroup_lattice_bilinear_pairing : AddSubgroup ℚ := AddSubgroup.zmultiples 1

theorem mem_integers_iff_int_coeq {t : ℚ} : t ∈ integers_as_addsubgroup_lattice_bilinear_pairing ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

theorem membership_via_pair_embedding {a : pair_of_rational_vectors (Fin g)} : a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) ↔ (∀ i, a.1 i ∈ integers_as_addsubgroup_lattice_bilinear_pairing) ∧ ∀ i, a.2 i ∈ integers_as_addsubgroup_lattice_bilinear_pairing := by
  simp only [growth_condition_transcendence_degree_bounds_6, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

theorem dot_product_integer_valued_lattice_bilinear_pairing {u v : Fin g → ℚ} (hu : ∀ i, u i ∈ integers_as_addsubgroup_lattice_bilinear_pairing) (ratio_le_sum_cross : ∀ i, v i ∈ integers_as_addsubgroup_lattice_bilinear_pairing) : u ⬝ᵥ v ∈ integers_as_addsubgroup_lattice_bilinear_pairing :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := mem_integers_iff_int_coeq.1 (hu i)
    obtain ⟨y, hy⟩ := mem_integers_iff_int_coeq.1 (ratio_le_sum_cross i)
    exact mem_integers_iff_int_coeq.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

theorem bilinear_form_integer_valued {a b : pair_of_rational_vectors (Fin g)} (ha : a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) (hb : b ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) : cross_term_matrix a b ∈ integers_as_addsubgroup_lattice_bilinear_pairing :=
  sub_mem (dot_product_integer_valued_lattice_bilinear_pairing (membership_via_pair_embedding.1 ha).1 (membership_via_pair_embedding.1 hb).2) (dot_product_integer_valued_lattice_bilinear_pairing (membership_via_pair_embedding.1 ha).2 (membership_via_pair_embedding.1 hb).1)

theorem lattice_membership_by_bilinear_form {a : pair_of_rational_vectors (Fin g)} (h : ∀ w ∈ growth_condition_transcendence_degree_bounds_6 (Fin g), cross_term_matrix w a ∈ integers_as_addsubgroup_lattice_bilinear_pairing) : a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ integers_as_addsubgroup_lattice_bilinear_pairing := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine membership_via_pair_embedding.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [cross_term_matrix] using h (0, Pi.single i 1) (membership_via_pair_embedding.2 ⟨fun _ => zero_mem _, s i⟩)
  · simpa [cross_term_matrix] using h (Pi.single i 1, 0) (membership_via_pair_embedding.2 ⟨s i, fun _ => zero_mem _⟩)

theorem bilinear_form_smul_left_lattice_bilinear_pairing (t : ℚ) (a b : pair_of_rational_vectors (Fin g)) : cross_term_matrix (t • a) b = t * cross_term_matrix a b := by
  simp [cross_term_matrix, mul_sub]

theorem bilinear_form_smul_right_lattice_bilinear_pairing (t : ℚ) (a b : pair_of_rational_vectors (Fin g)) : cross_term_matrix a (t • b) = t * cross_term_matrix a b := by
  simp [cross_term_matrix, mul_sub]

theorem pairing_add_left_lattice_bilinear_pairing (a a' b : pair_of_rational_vectors (Fin g)) : cross_term_matrix (a + a') b = cross_term_matrix a b + cross_term_matrix a' b := by
  simp only [cross_term_matrix, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem pairing_antisymmetric_dual_action_pairing (a b : pair_of_rational_vectors (Fin g)) : cross_term_matrix a b = -cross_term_matrix b a := by
  simp only [cross_term_matrix, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem pairing_zero_left_lattice_bilinear_pairing (b : pair_of_rational_vectors (Fin g)) : cross_term_matrix 0 b = 0 := by simp [cross_term_matrix]

theorem exists_b_mod_submodule {M : ℕ} (hM : M ≠ 0) {u : pair_of_rational_vectors (Fin g)} (hu : M • u ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) :
    ∃ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, u - project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ integers_as_addsubgroup_lattice_bilinear_pairing → ∃ j : Fin M, t - (j : ℚ) / M ∈ integers_as_addsubgroup_lattice_bilinear_pairing := fun t ht => by
    obtain ⟨z, hz⟩ := mem_integers_iff_int_coeq.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, mem_integers_iff_int_coeq.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((membership_via_pair_embedding.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((membership_via_pair_embedding.1 hu).2 i)
  exact ⟨(b₁, b₂), membership_via_pair_embedding.2 ⟨h₁, h₂⟩⟩

section
variable (h : theta_function_axiomatization r e θ)
include h

theorem e_zero_eq_one_antisymmetric_bilinear_lattice : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem e_mul_neg_eq_one_lattice_bilinear_pairing (t : ℚ) : e t * e (-t) = 1 := by rw [← h.add, add_neg_cancel, e_zero_eq_one_antisymmetric_bilinear_lattice h]

theorem e_ne_zero_x (t : ℚ) : e t ≠ 0 := left_ne_zero_of_mul_eq_one (e_mul_neg_eq_one_lattice_bilinear_pairing h t)

theorem e_nat_mul_pow_lattice_bilinear_pairing (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [e_zero_eq_one_antisymmetric_bilinear_lattice h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

theorem e_int_mul_eq_one_iff_lattice_bilinear_pairing (z : ℤ) (t : ℚ) : e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← e_nat_mul_pow_lattice_bilinear_pairing h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := e_mul_neg_eq_one_lattice_bilinear_pairing h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

theorem e_two_mul_eq_one_of_mem {t : ℚ} (ht : t ∈ integers_as_addsubgroup_lattice_bilinear_pairing) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := mem_integers_iff_int_coeq.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, e_int_mul_eq_one_iff_lattice_bilinear_pairing h, this, one_pow]

theorem mem_doubling_criterion (he : condition_P e) {m : ℕ} (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ integers_as_addsubgroup_lattice_bilinear_pairing)
    (h₁ : e (2 * t) = 1) : t ∈ integers_as_addsubgroup_lattice_bilinear_pairing := by
  obtain ⟨z, hz⟩ := mem_integers_iff_int_coeq.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by rw [hz]; field_simp, e_int_mul_eq_one_iff_lattice_bilinear_pairing h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact mem_integers_iff_int_coeq.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

theorem hensel_derivative_val_one_factorization (h₀ : (r : k) ≠ 0) (hs : theta_non_degenerate r θ) (he : condition_P e) {a : pair_of_rational_vectors (Fin g)}
    (ha : r • a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) {c : k} (hc : theta_term_vanishing_ideal_cone_geometry (r ^ 2) e θ a = c • theta_term_vanishing_ideal_cone_geometry (r ^ 2) e θ 0) :
    a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := by
  have poly_f : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 poly_f
  have hl : r ^ 2 • a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * cross_term_matrix u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, box_power, box_scalar_multiple⟩ := hs u
    obtain ⟨b, hb⟩ := exists_b_mod_submodule (pow_ne_zero 2 poly_f) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem box_power r))
    have p1 := h.affine_transform (project_to_tail b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (project_to_tail b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ box_scalar_multiple)
    have main_composite_result_height_bounds := congrFun hc b
    simp only [theta_term_vanishing_ideal_cone_geometry, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at main_composite_result_height_bounds
    rw [add_comm, h.affine_transform _ _ hl, pairing_antisymmetric_dual_action_pairing _ 0, pairing_zero_left_lattice_bilinear_pairing, neg_zero, e_zero_eq_one_antisymmetric_bilinear_lattice h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at main_composite_result_height_bounds
    have primrec2_pair_fst : cross_term_matrix β (r ^ 2 • a) ∈ integers_as_addsubgroup_lattice_bilinear_pairing := by
      have := bilinear_form_integer_valued box_power ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, bilinear_form_smul_left_lattice_bilinear_pairing, ← bilinear_form_smul_right_lattice_bilinear_pairing, Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have primrec2_const_second := e_two_mul_eq_one_of_mem h (sub_mem (bilinear_form_integer_valued hb hl) primrec2_pair_fst)
    have hecke_Hv_satisfies_condition : cross_term_matrix u (r ^ 2 • a) = cross_term_matrix (project_to_tail b) (r ^ 2 • a) +
        (cross_term_matrix (u + β - project_to_tail b) (r ^ 2 • a) - cross_term_matrix β (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← pairing_add_left_lattice_bilinear_pairing, add_sub_cancel, pairing_add_left_lattice_bilinear_pairing, add_sub_cancel_right]
    rw [hecke_Hv_satisfies_condition, mul_add, h.add, primrec2_const_second, mul_one, ← main_composite_result_height_bounds, h.add, two_mul, h.add]
    ring
  have var_index_eq := key 0 (by simp)
  rw [pairing_zero_left_lattice_bilinear_pairing, mul_zero, e_zero_eq_one_antisymmetric_bilinear_lattice h, mul_one] at var_index_eq
  refine lattice_membership_by_bilinear_form fun w hw => mem_doubling_criterion h he h₀ ?_ ?_
  · rw [← bilinear_form_smul_right_lattice_bilinear_pairing, Nat.cast_smul_eq_nsmul]
    exact bilinear_form_integer_valued hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← var_index_eq, mul_eq_left₀ (e_ne_zero_x h _), bilinear_form_smul_left_lattice_bilinear_pairing, ← Nat.cast_smul_eq_nsmul ℚ, bilinear_form_smul_right_lattice_bilinear_pairing, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem rank_one_proportionality {T I : Type} [AddCommGroup T] {x : T → I → k} (h : weighted_homogeneous_polynomial_law_theta_function_analytic_lattice r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, scaled_function_product_identity h e]
  ring

theorem inj (h : theta_function_axiomatization r e θ) (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : theta_non_degenerate r θ) (he : condition_P e)
    {a : pair_of_rational_vectors (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) {c : k}
    (hc : theta_term_vanishing_ideal_cone_geometry (r ^ 2) e θ a = c • theta_term_vanishing_ideal_cone_geometry (r ^ 2) e θ 0) : a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := by
  have L := hilbert_inequality_degree_bound h hr.two_le h₀ hs
  have affine_transform := fun a l hl => gaussian_sum_shift_formula_lattice_bilinear_pairing h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => hensel_derivative_val_one_factorization h h₀ hs he (a := a) ha (c := c) hc
  generalize theta_term_vanishing_ideal_cone_geometry (r ^ 2) e θ = x at L affine_transform st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => rank_one_proportionality L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := scaled_function_product_identity L (hC y) z i j
    rw [add_assoc, add_sub_assoc, hC, hC] at this
    refine mul_right_cancel₀ (mul_ne_zero hi hj) (Eq.trans ?_ this)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ad : ∀ y z, C (y + z) * C 0 = C y * C z := fun y z => by
    have e1 : (1 / 2 : ℚ) • (y + z) + (1 / 2 : ℚ) • (y + z) = y + z := by
      rw [← add_smul, add_halves, one_smul]
    generalize (1 / 2 : ℚ) • (y + z) = w at e1
    have nat_index_eq := q w w
    have pair_two_eq_add := q w (y - w)
    rw [e1, sub_self] at nat_index_eq
    rw [add_sub_cancel, show w - (y - w) = z by rw [sub_sub_eq_add_sub, e1, add_sub_cancel_left]]
      at pair_two_eq_add
    rw [nat_index_eq, pair_two_eq_add]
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
  have power_sum_product_bound : ∀ y, ∀ n : ℕ, C (n • y) / C 0 = (C y / C 0) ^ n := fun y n => by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      rw [succ_nsmul, eq_div_of_mul_eq z0 (ad _ y), pow_succ, ← ih]
      ring
  obtain ⟨K, hK⟩ := it m
  have K1 := inj 0 _ _ ((hK 0).symm.trans (affine_transform 0 _ ha))
  rw [div_self z0, one_pow, mul_one, pairing_zero_left_lattice_bilinear_pairing, add_zero] at K1
  have four : r ^ 4 • a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := lattice_membership_by_bilinear_form fun l hl => mem_doubling_criterion h he hm (by
    rw [← bilinear_form_smul_right_lattice_bilinear_pairing, Nat.cast_smul_eq_nsmul, smul_comm]
    exact bilinear_form_integer_valued hl (nsmul_mem ha _)) (by
    have nat_index_eq := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (affine_transform _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (e_ne_zero_x h _), ← power_sum_product_bound, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, bilinear_form_smul_left_lattice_bilinear_pairing, ← Nat.cast_smul_eq_nsmul ℚ, bilinear_form_smul_right_lattice_bilinear_pairing, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at nat_index_eq
    have pair_two_eq_add := affine_transform a l hl
    have pair_three_eq_mul := affine_transform 0 l hl
    have pair_four_eq_neg := hC 0
    rw [add_zero] at pair_four_eq_neg
    rw [zero_add, pairing_zero_left_lattice_bilinear_pairing, add_zero] at pair_three_eq_mul
    rw [hC, pair_three_eq_mul, pair_four_eq_neg, smul_smul, smul_smul, nat_index_eq, mul_add, h.add, pairing_antisymmetric_dual_action_pairing a] at pair_two_eq_add
    have pair_five_eq_inv : e ((r ^ 2 : ℕ) ^ 2 * cross_term_matrix l a) = e ((r ^ 2 : ℕ) ^ 2 * -cross_term_matrix l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (e_ne_zero_x h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ pair_two_eq_add)
    have bounded_isotropic_set_cardinality := e_mul_neg_eq_one_lattice_bilinear_pairing h ((r ^ 2 : ℕ) ^ 2 * cross_term_matrix l a)
    rw [← mul_neg, ← pair_five_eq_inv, ← h.add] at bounded_isotropic_set_cardinality
    rw [← bounded_isotropic_set_cardinality, ← Nat.cast_smul_eq_nsmul ℚ, bilinear_form_smul_right_lattice_bilinear_pairing]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) → a ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end group_action_lifting.T.lattice_bilinear_pairing
