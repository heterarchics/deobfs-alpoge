import Proofs.root_weight_diagonal_structure
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ}

theorem group_element_ad_commutation (ν) (u : Rˣ) (i) : H.nat_poly_bound_growth_bound_predicates ν u * ad H.L R (Pi.single i 1) = ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) : R) • (ad H.L R (Pi.single i 1) * H.nat_poly_bound_growth_bound_predicates ν u) := by
  rw [ad_single_basis_image]
  ext a b
  by_cases e : H.L.c i a b = 0
  · simp [graded_structure.nat_poly_bound_growth_bound_predicates, e]
  · simp [graded_structure.nat_poly_bound_growth_bound_predicates, H.to_onnf_abbrev _ _ _ e, _root_.zpow_add, mul_comm, mul_left_comm]
theorem group_element_property_algebraic_group_decomposition (ν) (u : Rˣ) : parabolic_automorphism_structure H.L (H.nat_poly_bound_growth_bound_predicates ν u) := of_commute_condition fun i => by
  rw [group_element_ad_commutation, graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_mulVec_single, ← smul_eq_mul _ (1 : R), Pi.single_smul, ad_smul_linear_bilinear_symplectic_bounds, smul_mul_assoc]
theorem group_element_mul (ν) (u v : Rˣ) : H.nat_poly_bound_growth_bound_predicates ν u * H.nat_poly_bound_growth_bound_predicates ν v = H.nat_poly_bound_growth_bound_predicates ν (u * v) := by simp [graded_structure.nat_poly_bound_growth_bound_predicates, _root_.mul_zpow]
theorem add_apply_2 (ν μ) (u : Rˣ) : H.nat_poly_bound_growth_bound_predicates ν u * H.nat_poly_bound_growth_bound_predicates μ u = H.nat_poly_bound_growth_bound_predicates (ν + μ) u := by simp [graded_structure.nat_poly_bound_growth_bound_predicates, _root_.zpow_add]
theorem one_in_span (ν) : H.nat_poly_bound_growth_bound_predicates ν (1 : Rˣ) = 1 := by simp [graded_structure.nat_poly_bound_growth_bound_predicates]
theorem ad_commutation_implies_root_vector_relation {g : sq_matrix n R} {c : R} (h : g * ad H.L R (Pi.single i 1) = c • (ad H.L R (Pi.single j 1) * g)) (a : R) : g * x H i a = x H j (c * a) * g := by
  simp only [x, pow_two, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc g, h, mul_assoc _ g,
    smul_smul, mul_assoc (ad H.L R (Pi.single j 1))]
  congr 2 <;> ring_nf
theorem group_element_root_vector_commutation (ν) (u : Rˣ) (i) (a : R) : H.nat_poly_bound_growth_bound_predicates ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.nat_poly_bound_growth_bound_predicates ν u :=
  ad_commutation_implies_root_vector_relation (group_element_ad_commutation ν u i) a

theorem so3_basis {X Y : sq_matrix n R} {h μ a b u w : R} (hh : 2 * h = 1) (hu : u = 1 + μ * a * b)
    (hw : u * w = 1) {v : vec_2 n R} (k : ℕ) (hk : k ≤ 2) (x0 : X *ᵥ v = 0) (x1 : X *ᵥ Y *ᵥ v = (k * μ) • v)
    (c0_prime_bound : X *ᵥ Y *ᵥ Y *ᵥ v = ((2 * k - 2) * μ) • Y *ᵥ v) (one_le_y_x : k = 0 → Y *ᵥ v = 0) (y2 : k ≤ 1 → Y *ᵥ Y *ᵥ v = 0) :
    (1 + a • X + (h * a ^ 2) • X ^ 2) *ᵥ (1 + b • Y + (h * b ^ 2) • Y ^ 2) *ᵥ v =
      u ^ k • (1 + (b * w) • Y + (h * (b * w) ^ 2) • Y ^ 2) *ᵥ v := by
  simp only [pow_two X, pow_two Y, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, x0, x1, c0_prime_bound, mulVec_zero, smul_zero, add_zero]
  interval_cases k
  · simp [one_le_y_x rfl]
  · simp only [y2 le_rfl]
    match_scalars <;> first | linear_combination -hu | linear_combination (-b) * hw
  · match_scalars
    · linear_combination (-u - 1 - μ * a * b) * hu + (μ * a * b) ^ 2 * (2 * h + 1) * hh
    · linear_combination (-b) * hu - b * u * hw + a * b ^ 2 * μ * hh
    · linear_combination (-h * b ^ 2 * (u * w + 1)) * hw
variable (H R ν) in
def p_adic_condition (k : ℤ) : Submodule R (vec_2 n R) := .pi {a | H.wt a ⬝ᵥ ν ≠ k} ⊥
theorem weight_submodule_ad_shift {k d : ℤ} {v : vec_2 n R} (h : v ∈ p_adic_condition H R ν k) (e : H.wt i ⬝ᵥ ν = d) : ad H.L R (Pi.single i 1) *ᵥ v ∈ p_adic_condition H R ν (k + d) :=
  fun a ha => show _ ⬝ᵥ _ = (0 : R) from Finset.sum_eq_zero fun b _ => by
    by_cases c : H.wt b ⬝ᵥ ν = k
    · exact mul_eq_zero_of_left (ad_single_in_weight_support (S := {H.wt i}) rfl a b fun f => ha (by
        rw [sub_eq_iff_eq_add.1 f, add_dotProduct, e, c, add_comm])) _
    · exact mul_eq_zero_of_right _ (h b c)
theorem diagonal_acts_as_scalar_on_weight_submodule {k : ℤ} {v : vec_2 n R} (h : v ∈ p_adic_condition H R ν k) (f : ℤ → R) : (diagonal fun a => f (H.wt a ⬝ᵥ ν)) *ᵥ v = f k • v :=
  funext fun a => by
    by_cases c : H.wt a ⬝ᵥ ν = k
    · simp [mulVec_diagonal, c]
    · simp [mulVec_diagonal, show v a = 0 from h a c]
theorem ad_single_i_single_i_zero (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [ad_single_basis_image, show H.L.c i a i = 0 by omega]
theorem single_in_weight_submodule_algebraic_group_decomposition (s) : Pi.single s (1 : R) ∈ p_adic_condition H R ν (H.wt s ⬝ᵥ ν) := fun _ f => Pi.single_eq_of_ne (fun g => f (by rw [g])) _
theorem weight_pair_condition.neg_2 (c : weight_pair_condition H i j m ν) : H.wt j = -H.wt i := eq_neg_of_add_eq_zero_right c.weight_inverse_exists
theorem weight_pair_condition.hi_expand (c : weight_pair_condition H i j m ν) : H.wt i ≠ 0 := fun f => by simpa [f] using c.two
theorem weight_pair_condition.delta_eq_difference (c : weight_pair_condition H i j m ν) : H.wt j ⬝ᵥ ν = -2 := by rw [c.neg_2, neg_dotProduct, c.two]
theorem weight_pair_condition.weight_at_j_nonzero (c : weight_pair_condition H i j m ν) : H.wt j ≠ 0 := fun f => by simpa [f] using c.delta_eq_difference
theorem weight_pair_condition.z (c : weight_pair_condition H i j m ν) {k v} (h : v ∈ p_adic_condition H R ν k) (f : k < -2 ∨ 2 < k) : v = 0 := funext fun a => h a fun g => by
  have := c.extract_witness_from_existential_bounded_field_degree_framework a; omega
theorem weight_pair_condition.commutator_span (c : weight_pair_condition H i j m ν) (γ : hypothesis_structure_nonzero_weights H R) {μ : R} (double_poly_map : 2 * μ = m) {k v} (h : v ∈ p_adic_condition H R ν k) :
    ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := by
  rw [← sub_eq_iff_eq_add', mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, ← diagonal_acts_as_scalar_on_weight_submodule h fun k => k * μ, ad_single_basis_image, ad_single_basis_image]
  congr 1
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun₂ c.commutator_x s t)
  refine γ.two.mul_left_cancel ?_
  by_cases f : s = t <;> simpa [f, Matrix.mul_apply, ← double_poly_map, mul_comm, mul_left_comm, mul_assoc, -zsmul_eq_mul] using this
theorem hypothesis_structure_nonzero_weights.unit_factor_of_two (γ : hypothesis_structure_nonzero_weights H R) {a : R} (h : IsUnit a) : ∃ μ : R, 2 * μ = a ∧ IsUnit μ :=
  ⟨Ring.inverse 2 * a, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul h⟩
theorem weight_pair_condition.one_2 (c : weight_pair_condition H i j m ν) (γ : hypothesis_structure_nonzero_weights H R) (hm : IsUnit (m : R)) (a b : R) (u : Rˣ) (e : 2 * u.1 = 2 + m * a * b) :
    x H i a * x H j b = x H j (b * u⁻¹.1) * H.nat_poly_bound_growth_bound_predicates ν u * x H i (a * u⁻¹.1) := by
  have hh := Ring.mul_inverse_cancel _ γ.two
  have hi := c.hi_expand
  have delta_eq_difference := c.delta_eq_difference
  have hj := c.weight_at_j_nonzero
  obtain ⟨μ, double_poly_map, mu⟩ := γ.unit_factor_of_two hm
  have z : ∀ {k v}, v ∈ p_adic_condition H R ν k → k < -2 ∨ 2 < k → v = 0 := c.z
  have commutator_x : ∀ {k v}, v ∈ p_adic_condition H R ν k → ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := c.commutator_span γ double_poly_map
  have top : ∀ (k : ℕ) {v}, k ≤ 2 → v ∈ p_adic_condition H R ν k → ad H.L R (Pi.single i 1) *ᵥ v = 0 →
      (x H i a * x H j b) *ᵥ v = (x H j (b * u⁻¹.1) * H.nat_poly_bound_growth_bound_predicates ν u * x H i (a * u⁻¹.1)) *ᵥ v := fun k v hk h x0 => by
    have h1 := weight_submodule_ad_shift h delta_eq_difference
    have x1 := commutator_x h
    have c0_prime_bound := commutator_x h1
    rw [x0, mulVec_zero, zero_add] at x1
    rw [x1, mulVec_smul, ← add_smul] at c0_prime_bound
    have y2 : k ≤ 1 → ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = 0 := fun f => z (weight_submodule_ad_shift h1 delta_eq_difference) (by omega)
    have := so3_basis (X := ad H.L R (Pi.single i 1)) (Y := ad H.L R (Pi.single j 1)) (a := a) (b := b) hh
      (γ.two.mul_left_cancel (by rw [e, ← double_poly_map]; ring)) u.mul_inv k hk x0 (by simpa using x1)
      (c0_prime_bound.trans (by congr 1; push_cast; ring)) (fun f => (γ.two.mul mu).neg.smul_eq_zero.1 (by
        rw [y2 (by omega), mulVec_zero, f] at c0_prime_bound; rw [c0_prime_bound]; congr 1; push_cast; ring)) y2
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show x H i (a * u⁻¹.1) *ᵥ v = v by
      simp [x, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, x0], graded_structure.nat_poly_bound_growth_bound_predicates, diagonal_acts_as_scalar_on_weight_submodule h fun k => ((u ^ k : Rˣ) : R), mulVec_smul]
    simpa only [x, zpow_natCast, Units.val_pow_eq_pow_val] using this
  have p1 := (γ.x_in_root_space hi a).mul (γ.x_in_root_space hj b)
  have p2 := ((γ.x_in_root_space hj (b * u⁻¹.1)).mul (group_element_property_algebraic_group_decomposition ν u)).mul (γ.x_in_root_space hi (a * u⁻¹.1))
  have sg : ∀ s, Pi.single s (1 : R) ∈ p_adic_condition H R ν (H.wt s ⬝ᵥ ν) := single_in_weight_submodule_algebraic_group_decomposition
  have fj : (x H i a * x H j b) *ᵥ Pi.single j 1 = (x H j (b * u⁻¹.1) * H.nat_poly_bound_growth_bound_predicates ν u * x H i (a * u⁻¹.1)) *ᵥ Pi.single j 1 := by
    have s0 := delta_eq_difference ▸ sg j
    have s1 := weight_submodule_ad_shift s0 c.two
    have s2 := weight_submodule_ad_shift s1 c.two
    have index_three := commutator_x s0
    have bound_iterated := commutator_x s1
    rw [ad_single_i_single_i_zero, mulVec_zero, eq_comm, add_eq_zero_iff_eq_neg] at index_three
    rw [index_three, mulVec_neg, mulVec_smul, eq_comm, ← eq_sub_iff_add_eq] at bound_iterated
    have d := fun k v (h : v ∈ p_adic_condition H R ν k) => diagonal_acts_as_scalar_on_weight_submodule h fun k => ((u ^ k : Rˣ) : R)
    simp only [← mulVec_mulVec, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), one_mulVec, ad_single_i_single_i_zero, mulVec_zero, smul_zero,
      add_zero, mulVec_add, mulVec_smul, graded_structure.nat_poly_bound_growth_bound_predicates, d _ _ s0, d _ _ s1, d _ _ s2, index_three, bound_iterated, mulVec_neg, mulVec_sub]
    have hw := u.mul_inv
    have hu : u.1 = 1 + μ * a * b := γ.two.mul_left_cancel (by rw [e, ← double_poly_map]; ring)
    norm_num only
    rw [zpow_zero, _root_.zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
    generalize u⁻¹.1 = w at *
    generalize Ring.inverse (2 : R) = h at *
    match_scalars <;> grind
  generalize x H i a * x H j b = P at *
  generalize x H j (b * u⁻¹.1) * H.nat_poly_bound_growth_bound_predicates ν u * x H i (a * u⁻¹.1) = Q at *
  have bounded_of_succ : ∀ {v}, P *ᵥ v = Q *ᵥ v → P *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single j 1) *ᵥ v := fun h => by rw [p1.commutator_x, p2.commutator_x, fj, h]
  have cn : ∀ {t : R} {v}, IsUnit t → P *ᵥ t • v = Q *ᵥ t • v → P *ᵥ v = Q *ᵥ v := fun f h =>
    f.smul_left_cancel.1 (by rwa [mulVec_smul, mulVec_smul] at h)
  have t2 := fun v (h : v ∈ p_adic_condition H R ν 2) => top 2 le_rfl h (z (weight_submodule_ad_shift h c.two) (by omega))
  have t1 := fun v (h : v ∈ p_adic_condition H R ν 1) => top 1 one_le_two h (z (weight_submodule_ad_shift h c.two) (by omega))
  have t0 : ∀ v ∈ p_adic_condition H R ν 0, P *ᵥ v = Q *ᵥ v := fun v h => by
    have h2 := weight_submodule_ad_shift h c.two
    have := top 0 zero_le_two (sub_mem (Submodule.smul_mem _ (2 * μ) h) (weight_submodule_ad_shift h2 delta_eq_difference)) (by
      rw [mulVec_sub, commutator_x h2, z (weight_submodule_ad_shift h2 c.two) (by omega), mulVec_smul]; simp)
    rw [mulVec_sub, mulVec_sub, bounded_of_succ (t2 _ h2), sub_left_inj] at this
    exact cn (γ.two.mul mu) this
  have mk_indexed_function : ∀ {k v}, v ∈ p_adic_condition H R ν k → k < 0 → IsUnit ((k : R) * μ) → P *ᵥ ad H.L R (Pi.single i 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single i 1) *ᵥ v → P *ᵥ v = Q *ᵥ v :=
    fun h f g t => cn g (by
      have := commutator_x h
      rw [z (weight_submodule_ad_shift h delta_eq_difference) (by omega), mulVec_zero, eq_comm, add_eq_zero_iff_neg_eq] at this
      rw [← this, mulVec_neg, mulVec_neg, bounded_of_succ t])
  refine Matrix.ext_of_mulVec_single fun s => ?_
  have h := sg s
  obtain ⟨l1, choice_q_H_pi_bound⟩ := c.extract_witness_from_existential_bounded_field_degree_framework s
  generalize H.wt s ⬝ᵥ ν = k at *
  interval_cases k
  exacts [mk_indexed_function h (by omega) (by simpa using (γ.two.mul mu).neg) (t0 _ (weight_submodule_ad_shift h c.two)),
    mk_indexed_function h (by omega) (by simpa using mu) (t1 _ (weight_submodule_ad_shift h c.two)), t0 _ h, t1 _ h, t2 _ h]

end almost_complex_lattice_automorphic.algebraic_group_decomposition
