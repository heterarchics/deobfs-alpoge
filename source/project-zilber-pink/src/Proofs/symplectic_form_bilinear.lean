import Proofs.gaussian_sum_divisibility

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds.number_theoretic_transfer
variable {g : ℕ}

lemma span_mutual_containment_equality (a b : lie_algebra_basis_structure g) : closure_transfer_across_spans a b = ∑ j, (a (.inr j) * b (.inl j) - a (.inl j) * b (.inr j)) := by
  have : J (Fin g) ℤ *ᵥ b = Sum.elim (fun j => - b (.inr j)) (fun j => b (.inl j)) := by
    rw [J, fromBlocks_mulVec]; ext (j | j) <;> simp [neg_mulVec]
  rw [closure_transfer_across_spans, this, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]; ring
lemma symplectic_form_antisymmetry (a b : lie_algebra_basis_structure g) : closure_transfer_across_spans b a = -closure_transfer_across_spans a b := by
  rw [span_mutual_containment_equality, span_mutual_containment_equality, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
@[simp] lemma symplectic_form_self_zero (a : lie_algebra_basis_structure g) : closure_transfer_across_spans a a = 0 := by have := symplectic_form_antisymmetry a a; omega
@[simp] lemma symplectic_form_add_left_valuation_gauss_sum_transcendence (a b c : lie_algebra_basis_structure g) : closure_transfer_across_spans (a + b) c = closure_transfer_across_spans a c + closure_transfer_across_spans b c := by simp [closure_transfer_across_spans, add_dotProduct]
@[simp] lemma symplectic_form_add_right_valuation_gauss_sum_transcendence (a b c : lie_algebra_basis_structure g) : closure_transfer_across_spans a (b + c) = closure_transfer_across_spans a b + closure_transfer_across_spans a c := by
  simp [closure_transfer_across_spans, mulVec_add, dotProduct_add]
@[simp] lemma symplectic_form_smul_left_valuation_gauss_sum_transcendence (k : ℤ) (a b : lie_algebra_basis_structure g) : closure_transfer_across_spans (k • a) b = k * closure_transfer_across_spans a b := by
  rw [closure_transfer_across_spans, closure_transfer_across_spans, smul_dotProduct, smul_eq_mul]
@[simp] lemma symplectic_form_smul_right_valuation_gauss_sum_transcendence (k : ℤ) (a b : lie_algebra_basis_structure g) : closure_transfer_across_spans a (k • b) = k * closure_transfer_across_spans a b := by
  rw [closure_transfer_across_spans, closure_transfer_across_spans, mulVec_smul, dotProduct_smul, smul_eq_mul]
@[simp] lemma symplectic_form_neg_left (a b : lie_algebra_basis_structure g) : closure_transfer_across_spans (-a) b = -closure_transfer_across_spans a b := by simp [closure_transfer_across_spans]
@[simp] lemma symplectic_form_neg_right (a b : lie_algebra_basis_structure g) : closure_transfer_across_spans a (-b) = -closure_transfer_across_spans a b := by simp [closure_transfer_across_spans, mulVec_neg]
@[simp] lemma symplectic_form_sub_left (a b c : lie_algebra_basis_structure g) : closure_transfer_across_spans (a - b) c = closure_transfer_across_spans a c - closure_transfer_across_spans b c := by
  rw [sub_eq_add_neg, symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_neg_left]; ring
@[simp] lemma symplectic_form_sub_right (a b c : lie_algebra_basis_structure g) : closure_transfer_across_spans a (b - c) = closure_transfer_across_spans a b - closure_transfer_across_spans a c := by
  rw [sub_eq_add_neg, symplectic_form_add_right_valuation_gauss_sum_transcendence, symplectic_form_neg_right]; ring
@[simp] lemma symplectic_form_zero_left_arg (a : lie_algebra_basis_structure g) : closure_transfer_across_spans 0 a = 0 := by simp [closure_transfer_across_spans]
@[simp] lemma symplectic_form_zero_right_arg (a : lie_algebra_basis_structure g) : closure_transfer_across_spans a 0 = 0 := by simp [closure_transfer_across_spans]
lemma tensor_product_smul_compat (k : ℤ) (n : lie_algebra_basis_structure g) : reindexed_product_function (k • n) = k ^ 2 * reindexed_product_function n := by
  rw [reindexed_product_function, reindexed_product_function, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : lie_algebra_basis_structure g → F}

lemma neg_z_bound (S : zeta_measure_structure h ζ u) (a : ℤ) : ζ a * ζ (-a) = 1 := by rw [← S.add_bound_bounded_arithmetic_instances_2, add_neg_cancel, S.z0]
lemma zeta_is_unit_valuation_gauss_sum_transcendence (S : zeta_measure_structure h ζ u) (a : ℤ) : IsUnit (ζ a) := IsUnit.of_mul_eq_one _ (neg_z_bound S a)
lemma zeta_mul_pow (S : zeta_measure_structure h ζ u) (a : ℤ) (n : ℕ) : ζ (n * a) = ζ a ^ n := by
  induction n with
  | zero => simp [S.z0]
  | succ n ih => rw [pow_succ, ← ih, ← S.add_bound_bounded_arithmetic_instances_2]; congr 1; push_cast; ring
lemma mul_bound_bounded_arithmetic_instances_2 (S : zeta_measure_structure h ζ u) {t : ℤ} (ht : ζ t = 1) (n : ℤ) : ζ (t * n) = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [mul_comm, zeta_mul_pow S, ht, one_pow]
  · have := neg_z_bound S (k * t)
    rw [zeta_mul_pow S, ht, one_pow, one_mul] at this
    rw [← this]; congr 1; ring
lemma zeta_eight_h_sq_eq_one (S : zeta_measure_structure h ζ u) (n : ℤ) : ζ (8 * h ^ 2 * n) = 1 := by
  refine mul_bound_bounded_arithmetic_instances_2 S ?_ n
  have : 8 * h ^ 2 = 4 * h ^ 2 + 4 * h ^ 2 := by ring
  rw [this, S.add_bound_bounded_arithmetic_instances_2, S.zeta_val_neg_one]; ring
lemma zeta_periodic_mod (S : zeta_measure_structure h ζ u) {a b : ℤ} (n : ℤ) (e : a = b + 8 * h ^ 2 * n) : ζ a = ζ b := by
  rw [e, S.add_bound_bounded_arithmetic_instances_2, zeta_eight_h_sq_eq_one S, mul_one]
lemma u_shift_by_smul (S : zeta_measure_structure h ζ u) (a n : lie_algebra_basis_structure g) : u (a + (4 * h) • n) = ζ (4 * h * closure_transfer_across_spans n a) * u a := by
  have : (4 * h) • n = (2 * h) • ((2 : ℤ) • n) := by module
  rw [this, S.affine_transform, tensor_product_smul_compat, symplectic_form_smul_left_valuation_gauss_sum_transcendence]
  congr 1
  exact zeta_periodic_mod S (2 * reindexed_product_function n) (by ring)

lemma structure_map_ring_hom {F' : Type} [CommRing F'] (S : zeta_measure_structure h ζ u) (f : F →+* F') :
    zeta_measure_structure h (fun n => f (ζ n)) (fun a => f (u a)) where
  z0 := by simp [S.z0]
  add_bound_bounded_arithmetic_instances_2 a b := by simp [S.add_bound_bounded_arithmetic_instances_2]
  zeta_val_neg_one := by simp [S.zeta_val_neg_one]
  even a := by simp [S.even]
  affine_transform a n := by simp only [S.affine_transform, map_mul]
  base_case_trivial_2 := S.base_case_trivial_2.imp fun s R a b c d y e => by
    have := congrArg f (R a b c d y e)
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using this
lemma structure_of_map_injective {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : zeta_measure_structure h (fun n => f (ζ n)) (fun a => f (u a))) : zeta_measure_structure h ζ u where
  z0 := hf (by simpa using S.z0)
  add_bound_bounded_arithmetic_instances_2 a b := hf (by simpa using S.add_bound_bounded_arithmetic_instances_2 a b)
  zeta_val_neg_one := hf (by simpa using S.zeta_val_neg_one)
  even a := hf (S.even a)
  affine_transform a n := hf (by simpa only [map_mul] using S.affine_transform a n)
  base_case_trivial_2 := S.base_case_trivial_2.imp fun s R a b c d y e => hf (by
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)
lemma structure_scale_u (S : zeta_measure_structure h ζ u) (κ : F) : zeta_measure_structure h ζ (fun a => κ * u a) where
  z0 := S.z0
  add_bound_bounded_arithmetic_instances_2 := S.add_bound_bounded_arithmetic_instances_2
  zeta_val_neg_one := S.zeta_val_neg_one
  even a := by simp [S.even]
  affine_transform a n := by simp only [S.affine_transform]; ring
  base_case_trivial_2 := S.base_case_trivial_2.imp fun s R a b c d y e => by
    have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
    simp only [Finset.mul_sum] at this
    refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))
lemma structure_rescale_k (k : ℤ) (S : zeta_measure_structure (k * h) ζ u) :
    zeta_measure_structure h (fun n => ζ (k ^ 2 * n)) (fun a => u (k • a)) where
  z0 := by simp [S.z0]
  add_bound_bounded_arithmetic_instances_2 a b := by rw [mul_add, S.add_bound_bounded_arithmetic_instances_2]
  zeta_val_neg_one := by rw [← S.zeta_val_neg_one]; congr 1; ring
  even a := by rw [smul_neg, S.even]
  affine_transform a n := by
    have : k • (a + (2 * h) • n) = k • a + (2 * (k * h)) • n := by module
    rw [this, S.affine_transform, symplectic_form_smul_right_valuation_gauss_sum_transcendence]; congr 2; ring
  base_case_trivial_2 := S.base_case_trivial_2.imp fun s R a b c d y e => by
    have e' : k • a + k • b + k • c + k • d + (2 : ℤ) • (k • y) = 0 := by
      have := congrArg (fun t => k • t) e
      simp only [smul_zero] at this
      rw [← this]; module
    rw [R _ _ _ _ _ e']
    refine Finset.sum_congr rfl fun m _ => ?_
    have q : ∀ x : lie_algebra_basis_structure g, k • x + k • y + (k * h) • unit_factor_of_two m = k • (x + y + h • unit_factor_of_two m) := fun x => by module
    rw [q, q, q, q, symplectic_form_smul_left_valuation_gauss_sum_transcendence]; congr 2; ring
lemma rescale_k (k : ℤ) (H : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (k * h) u) : nonvanishing_on_set_homogeneous_polynomial_nonvanishing h (fun a => u (k • a)) := fun a => by
  obtain ⟨m, hm⟩ := H (k • a)
  refine ⟨m, ?_⟩
  have : k • (a + h • m) = k • a + (k * h) • m := by module
  simpa only [this] using hm
end ring

lemma periodic_function_finite_range {α : Type} (f : lie_algebra_basis_structure g → α) {N : ℤ} (hN : N ≠ 0) (hf : ∀ a n, f (a + N • n) = f a) :
    (Set.range f).Finite := by
  refine ((Set.finite_Icc (0 : lie_algebra_basis_structure g) fun _ => |N|).image f).subset ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨fun i => a i % N, ⟨fun i => Int.emod_nonneg _ hN, fun i => (Int.emod_lt_abs _ hN).le⟩, ?_⟩
  rw [← hf _ fun i => a i / N]
  congr 1; ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Int.emod_add_mul_ediv _ _
lemma finite_family_valuation_bounded {α : Type} [LinearOrder α] (f : lie_algebra_basis_structure g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_max_image _ id (periodic_function_finite_range f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩
lemma periodic_function_attains_min {α : Type} [LinearOrder α] (f : lie_algebra_basis_structure g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f a ≤ f b := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_min_image _ id (periodic_function_finite_range f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩

lemma valuation_integral_basis_existence {Q ι : Type} [AddCommGroup Q] (p : ι → Q) (hf : (Set.range p).Finite)
    (h : ∀ a, ∃ b c, p a = (2 : ℤ) • (p b + p c)) : ∃ D : ℕ, Odd D ∧ ∀ a, D • p a = 0 := by
  obtain ⟨r, hr, h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (Submodule.span ℤ (Set.range p)) (Submodule.fg_span hf) (by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, c, e⟩ := h a
      rw [e]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
        (add_mem (Submodule.subset_span ⟨b, rfl⟩) (Submodule.subset_span ⟨c, rfl⟩)))
  rw [Ideal.mem_span_singleton] at hr
  refine ⟨r.natAbs, ?_, fun a => ?_⟩
  · rw [Int.natAbs_odd]; obtain ⟨k, hk⟩ := hr; exact ⟨k, by omega⟩
  · have := h0 _ (Submodule.subset_span ⟨a, rfl⟩)
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq r with e | e
    · rw [← e]; exact this
    · rw [← neg_eq_zero, ← neg_smul, ← e]; exact this

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

structure quadratic_form_pair_valuation_gauss_sum_transcendence (h : ℤ) (φ ψ : lie_algebra_basis_structure g → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  base_case_trivial_2 : ∀ a b c d y : lie_algebra_basis_structure g, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : lie_algebra_basis_structure g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • m) * φ (b + y + h • m) * φ (c + y + h • m) * φ (d + y + h • m)
  le : ∀ a m, φ (a + h • m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • m) = ψ a
variable {h l : ℤ} {φ ψ : lie_algebra_basis_structure g → Γ}

lemma quadratic_form_pair_valuation_gauss_sum_transcendence.r_le_f_r (T : quadratic_form_pair_valuation_gauss_sum_transcendence h φ ψ) (a b m : lie_algebra_basis_structure g) (e : b = a + h • m) : φ b ≤ ψ a := e ▸ T.le a m
lemma quadratic_form_pair_valuation_gauss_sum_transcendence.phi_le_psi_of_neg_shift (T : quadratic_form_pair_valuation_gauss_sum_transcendence h φ ψ) (a b m : lie_algebra_basis_structure g) (e : b = -(a + h • m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma quadratic_form_pair_valuation_gauss_sum_transcendence.affine_transform (T : quadratic_form_pair_valuation_gauss_sum_transcendence h φ ψ) (a n : lie_algebra_basis_structure g) : ψ (a + h • n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • n)
    rw [← hm]; exact T.r_le_f_r _ _ (n + m) (by module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.r_le_f_r _ _ (m - n) (by module)

lemma quadratic_form_pair_valuation_gauss_sum_transcendence.psi_product_lower_bound (T : quadratic_form_pair_valuation_gauss_sum_transcendence (2 * l) φ ψ) (X Y : lie_algebra_basis_structure g) :
    ∃ s : lie_algebra_basis_structure g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 ≤ (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨double_poly_map, h2⟩ := T.ex (X - Y)
  obtain ⟨ad_J_is_idempotent_cubed, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + double_poly_map + (2 : ℤ) • ad_J_is_idempotent_cubed := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.base_case_trivial_2 (X + Y + (2 * l) • m1) (X - Y + (2 * l) • double_poly_map) (0 + (2 * l) • ad_J_is_idempotent_cubed)
    (0 + (2 * l) • ad_J_is_idempotent_cubed) (-X - l • s) (by rw [hs]; module)
  rw [h1, h2, h3] at hm
  refine ⟨s, hm.trans ?_⟩
  have e1 := T.r_le_f_r (Y + l • s) (X + Y + (2 * l) • m1 + (-X - l • s) + (2 * l) • m) (m1 + m - s) (by module)
  have e2 := T.phi_le_psi_of_neg_shift (Y + l • s) (X - Y + (2 * l) • double_poly_map + (-X - l • s) + (2 * l) • m) (-double_poly_map - m) (by module)
  have g_inverse_lipschitz := T.phi_le_psi_of_neg_shift (X + l • s) (0 + (2 * l) • ad_J_is_idempotent_cubed + (-X - l • s) + (2 * l) • m) (-ad_J_is_idempotent_cubed - m) (by module)
  calc _ ≤ ψ (Y + l • s) * ψ (Y + l • s) * ψ (X + l • s) * ψ (X + l • s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) g_inverse_lipschitz) g_inverse_lipschitz
    _ = _ := by rw [sq]; ac_rfl
lemma quadratic_form_pair_valuation_gauss_sum_transcendence.psi_product_inequality (T : quadratic_form_pair_valuation_gauss_sum_transcendence (2 * l) φ ψ) (X Y s : lie_algebra_basis_structure g) :
    (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • s)
  obtain ⟨shift_two, h2⟩ := T.ex (Y + l • s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • s + (2 * l) • n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • s + (2 * l) • shift_two := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.base_case_trivial_2 p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.r_le_f_r 0 (p + -p + (2 * l) • m) m (by module)
  have e2 := T.phi_le_psi_of_neg_shift (X - Y) (q + -p + (2 * l) • m) (n1 - shift_two - m) (by rw [hp, hq]; module)
  have g_inverse_lipschitz := T.phi_le_psi_of_neg_shift (X + Y) (-q + -p + (2 * l) • m) (s + n1 + shift_two - m) (by rw [hp, hq]; module)
  calc _ = ψ (X + l • s) * ψ (X + l • s) * ψ (Y + l • s) * ψ (Y + l • s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2) g_inverse_lipschitz
    _ = _ := by ac_rfl
lemma quadratic_form_pair_valuation_gauss_sum_transcendence.diagonal_torus_element_root_group_frobenius (T : quadratic_form_pair_valuation_gauss_sum_transcendence (2 * l) φ ψ) (X Y : lie_algebra_basis_structure g) :
    ∃ s : lie_algebra_basis_structure g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨s, hs⟩ := T.psi_product_lower_bound X Y
  exact ⟨s, le_antisymm hs (T.psi_product_inequality X Y s)⟩

lemma quadratic_form_pair_valuation_gauss_sum_transcendence.z_in_odd_power_span (T : quadratic_form_pair_valuation_gauss_sum_transcendence (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) (H : Subgroup Γˣ)
    (hc : ∀ c, Units.mk0 _ (h0 (l • c)) ∈ H) : ∃ D : ℕ, Odd D ∧ ∀ a, Units.mk0 _ (h0 a) ^ D ∈ H := by
  obtain ⟨k, hk⟩ := hl
  let p : lie_algebra_basis_structure g → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (h0 a))
  have p1 : ∀ c, p (l • c) = 1 := fun c => (QuotientGroup.eq_one_iff _).2 (hc c)
  have p0 : p 0 = 1 := by simpa using p1 0
  obtain ⟨D, hD, hp⟩ := valuation_integral_basis_existence (fun a => Additive.ofMul (p a))
    (periodic_function_finite_range _ (N := 2 * l) (by omega) fun a n => by simp only [p, T.affine_transform]) fun a => by
      obtain ⟨s, hs⟩ := T.diagonal_torus_element_root_group_frobenius ((-k) • a + l • a) ((-k) • a)
      have e1 : (-k) • a + l • a + (-k) • a = a := by rw [hk]; module
      have e2 : (-k) • a + l • a - (-k) • a = l • a := by module
      rw [e1, e2] at hs
      refine ⟨(-k) • a + l • a + l • s, (-k) • a + l • s, ?_⟩
      have : p a * p (l • a) * p 0 * p 0 = (p ((-k) • a + l • a + l • s) * p ((-k) • a + l • s)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext; simpa using hs
      rw [p1, p0, mul_one, mul_one, mul_one] at this
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul]
  refine ⟨D, hD, fun a => ?_⟩
  have := hp a
  rw [← ofMul_pow, ofMul_eq_zero] at this
  exact (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)

lemma quadratic_form_pair_valuation_gauss_sum_transcendence.matrix_image (T : quadratic_form_pair_valuation_gauss_sum_transcendence (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, ∃ n : ℤ, ψ (l • c) ^ e = t ^ n) :
    ∃ D : ℕ, Odd D ∧ ∀ a, ∃ k : ℤ, ψ a ^ (D * e) = t ^ k := by
  obtain ⟨D, hD, hp⟩ := T.z_in_odd_power_span hl h0 ((Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)) fun c => by
    obtain ⟨n, hn⟩ := hc c
    exact ⟨n, by ext; simpa using hn.symm⟩
  refine ⟨D, hD, fun a => ?_⟩
  obtain ⟨k, hk⟩ := hp a
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]; simpa using this.symm

lemma quadratic_form_pair_valuation_gauss_sum_transcendence.lift_preserves_property_probabilistic_independence_bounds (T : quadratic_form_pair_valuation_gauss_sum_transcendence (2 * l) φ ψ) (hl : l ≠ 0) (h0 : ∀ a, ψ a ≠ 0) (hc : ∀ c, ψ (l • c) = 1)
    (a : lie_algebra_basis_structure g) : ψ a = 1 := by
  have z : ψ 0 = 1 := by simpa using hc 0
  have up : ∀ a, ψ a ≤ 1 := by
    obtain ⟨b, hb⟩ := finite_family_valuation_bounded ψ (N := 2 * l) (by omega) T.affine_transform
    have := T.psi_product_inequality b b 0
    rw [smul_zero, add_zero, sub_self, z, mul_one, mul_one, mul_one] at this
    have h3 : ψ b ^ 3 * ψ b ≤ 1 * ψ b := by
      rw [one_mul]; refine le_trans (le_of_eq ?_) (this.trans (hb _)); rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 b))
    exact fun a => (hb a).trans ((pow_le_one_iff_of_nonneg zero_le' (by norm_num)).1 h4)
  have key : ∀ a, ∃ s, ∀ s', ψ (a + l • s') ≤ ψ (a + l • s) := fun a =>
    finite_family_valuation_bounded (fun s => ψ (a + l • s)) (N := 2) (by norm_num) fun s n => by
      have : a + l • (s + (2 : ℤ) • n) = a + l • s + (2 * l) • n := by module
      rw [this, T.affine_transform]
  choose s hs using key
  obtain ⟨b, hb⟩ := periodic_function_attains_min (fun a => ψ (a + l • s a)) hl fun a n => by
    apply le_antisymm
    · refine le_trans (le_of_eq ?_) (hs a (n + s (a + l • n))); congr 1; module
    · refine le_trans (le_of_eq ?_) (hs (a + l • n) (s a - n)); congr 1; module
  have hb1 : 1 ≤ ψ (b + l • s b) := by
    obtain ⟨r, hr⟩ := T.psi_product_lower_bound (b + l • s (b + b)) b
    have e1 : b + l • s (b + b) + b = b + b + l • s (b + b) := by module
    have e2 : b + l • s (b + b) - b = l • s (b + b) := by module
    have g_inverse_lipschitz : b + l • s (b + b) + l • r = b + l • (s (b + b) + r) := by module
    rw [e1, e2, g_inverse_lipschitz, hc, z, mul_one, mul_one, mul_one] at hr
    have h3 : 1 * ψ (b + l • s b) ≤ ψ (b + l • s b) ^ 3 * ψ (b + l • s b) := by
      rw [one_mul]
      refine ((hb _).trans hr).trans (le_trans (pow_le_pow_left₀ zero_le' (mul_le_mul' (hs _ _) (hs _ _)) 2)
        (le_of_eq ?_))
      rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 _))
    exact (one_le_pow_iff_of_nonneg zero_le' (by norm_num)).1 h4
  have h1 : ψ (a + l • s a) = 1 := le_antisymm (up _) (hb1.trans (hb a))
  have := T.psi_product_inequality (a + l • s a) (l • s a) 0
  rw [smul_zero, add_zero, add_zero, h1, hc, z, add_sub_cancel_right] at this
  refine le_antisymm (up a) ?_
  simp only [mul_one, one_pow] at this
  exact this.trans (mul_le_of_le_one_left' (up _))
end trop

end matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
