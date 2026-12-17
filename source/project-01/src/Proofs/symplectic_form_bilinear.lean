import Proofs.gaussian_sum_divisibility

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
open Matrix matrix_quadratic_form_bounds.number_theoretic_transfer
variable {g : ℕ}

lemma mutual_span_equality (a b : finite_index_full_lattice g) : card_product_bound_T a b = ∑ j, (a (.inr j) * b (.inl j) - a (.inl j) * b (.inr j)) := by
  have : J (Fin g) ℤ *ᵥ b = Sum.elim (fun j => - b (.inr j)) (fun j => b (.inl j)) := by
    rw [J, fromBlocks_mulVec]; ext (j | j) <;> simp [neg_mulVec]
  rw [card_product_bound_T, this, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]; ring
lemma symplectic_form_antisymmetry (a b : finite_index_full_lattice g) : card_product_bound_T b a = -card_product_bound_T a b := by
  rw [mutual_span_equality, mutual_span_equality, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
@[simp] lemma symplectic_form_self_zero (a : finite_index_full_lattice g) : card_product_bound_T a a = 0 := by have := symplectic_form_antisymmetry a a; omega
@[simp] lemma symplectic_form_add_left_valuation_gauss_sum_transcendence (a b c : finite_index_full_lattice g) : card_product_bound_T (a + b) c = card_product_bound_T a c + card_product_bound_T b c := by simp [card_product_bound_T, add_dotProduct]
@[simp] lemma symplectic_form_add_right_valuation_gauss_sum_transcendence (a b c : finite_index_full_lattice g) : card_product_bound_T a (b + c) = card_product_bound_T a b + card_product_bound_T a c := by
  simp [card_product_bound_T, mulVec_add, dotProduct_add]
@[simp] lemma symplectic_form_smul_left_valuation_gauss_sum_transcendence (k : ℤ) (a b : finite_index_full_lattice g) : card_product_bound_T (k • a) b = k * card_product_bound_T a b := by
  rw [card_product_bound_T, card_product_bound_T, smul_dotProduct, smul_eq_mul]
@[simp] lemma symplectic_form_smul_right_valuation_gauss_sum_transcendence (k : ℤ) (a b : finite_index_full_lattice g) : card_product_bound_T a (k • b) = k * card_product_bound_T a b := by
  rw [card_product_bound_T, card_product_bound_T, mulVec_smul, dotProduct_smul, smul_eq_mul]
@[simp] lemma symplectic_form_neg_left (a b : finite_index_full_lattice g) : card_product_bound_T (-a) b = -card_product_bound_T a b := by simp [card_product_bound_T]
@[simp] lemma symplectic_form_neg_right (a b : finite_index_full_lattice g) : card_product_bound_T a (-b) = -card_product_bound_T a b := by simp [card_product_bound_T, mulVec_neg]
@[simp] lemma symplectic_form_sub_left (a b c : finite_index_full_lattice g) : card_product_bound_T (a - b) c = card_product_bound_T a c - card_product_bound_T b c := by
  rw [sub_eq_add_neg, symplectic_form_add_left_valuation_gauss_sum_transcendence, symplectic_form_neg_left]; ring
@[simp] lemma symplectic_form_sub_right (a b c : finite_index_full_lattice g) : card_product_bound_T a (b - c) = card_product_bound_T a b - card_product_bound_T a c := by
  rw [sub_eq_add_neg, symplectic_form_add_right_valuation_gauss_sum_transcendence, symplectic_form_neg_right]; ring
@[simp] lemma symplectic_form_zero_left_arg (a : finite_index_full_lattice g) : card_product_bound_T 0 a = 0 := by simp [card_product_bound_T]
@[simp] lemma symplectic_form_zero_right_arg (a : finite_index_full_lattice g) : card_product_bound_T a 0 = 0 := by simp [card_product_bound_T]
lemma quadratic_form_smul_valuation_gauss_sum_transcendence (k : ℤ) (n : finite_index_full_lattice g) : sign_of_bool (k • n) = k ^ 2 * sign_of_bool n := by
  rw [sign_of_bool, sign_of_bool, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : finite_index_full_lattice g → F}

lemma zeta_mul_neg_eq_one (S : graded_system h ζ u) (a : ℤ) : ζ a * ζ (-a) = 1 := by rw [← S.add_le_pow_succ, add_neg_cancel, S.z0]
lemma zeta_is_unit_valuation_gauss_sum_transcendence (S : graded_system h ζ u) (a : ℤ) : IsUnit (ζ a) := IsUnit.of_mul_eq_one _ (zeta_mul_neg_eq_one S a)
lemma zeta_mul_pow (S : graded_system h ζ u) (a : ℤ) (n : ℕ) : ζ (n * a) = ζ a ^ n := by
  induction n with
  | zero => simp [S.z0]
  | succ n ih => rw [pow_succ, ← ih, ← S.add_le_pow_succ]; congr 1; push_cast; ring
lemma mul_le_pow_2 (S : graded_system h ζ u) {t : ℤ} (ht : ζ t = 1) (n : ℤ) : ζ (t * n) = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [mul_comm, zeta_mul_pow S, ht, one_pow]
  · have := zeta_mul_neg_eq_one S (k * t)
    rw [zeta_mul_pow S, ht, one_pow, one_mul] at this
    rw [← this]; congr 1; ring
lemma zeta_eight_h_sq_eq_one (S : graded_system h ζ u) (n : ℤ) : ζ (8 * h ^ 2 * n) = 1 := by
  refine mul_le_pow_2 S ?_ n
  have : 8 * h ^ 2 = 4 * h ^ 2 + 4 * h ^ 2 := by ring
  rw [this, S.add_le_pow_succ, S.zeta_val_neg_one]; ring
lemma zeta_periodic_mod (S : graded_system h ζ u) {a b : ℤ} (n : ℤ) (e : a = b + 8 * h ^ 2 * n) : ζ a = ζ b := by
  rw [e, S.add_le_pow_succ, zeta_eight_h_sq_eq_one S, mul_one]
lemma u_shift_by_smul (S : graded_system h ζ u) (a n : finite_index_full_lattice g) : u (a + (4 * h) • n) = ζ (4 * h * card_product_bound_T n a) * u a := by
  have : (4 * h) • n = (2 * h) • ((2 : ℤ) • n) := by module
  rw [this, S.affine_transform, quadratic_form_smul_valuation_gauss_sum_transcendence, symplectic_form_smul_left_valuation_gauss_sum_transcendence]
  congr 1
  exact zeta_periodic_mod S (2 * sign_of_bool n) (by ring)

lemma structure_map_ring_hom {F' : Type} [CommRing F'] (S : graded_system h ζ u) (f : F →+* F') :
    graded_system h (fun n => f (ζ n)) (fun a => f (u a)) where
  z0 := by simp [S.z0]
  add_le_pow_succ a b := by simp [S.add_le_pow_succ]
  zeta_val_neg_one := by simp [S.zeta_val_neg_one]
  even a := by simp [S.even]
  affine_transform a n := by simp only [S.affine_transform, map_mul]
  taylor_product_expansion := S.taylor_product_expansion.imp fun s R a b c d y e => by
    have := congrArg f (R a b c d y e)
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using this
lemma structure_of_map_injective {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : graded_system h (fun n => f (ζ n)) (fun a => f (u a))) : graded_system h ζ u where
  z0 := hf (by simpa using S.z0)
  add_le_pow_succ a b := hf (by simpa using S.add_le_pow_succ a b)
  zeta_val_neg_one := hf (by simpa using S.zeta_val_neg_one)
  even a := hf (S.even a)
  affine_transform a n := hf (by simpa only [map_mul] using S.affine_transform a n)
  taylor_product_expansion := S.taylor_product_expansion.imp fun s R a b c d y e => hf (by
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)
lemma structure_scale_u (S : graded_system h ζ u) (κ : F) : graded_system h ζ (fun a => κ * u a) where
  z0 := S.z0
  add_le_pow_succ := S.add_le_pow_succ
  zeta_val_neg_one := S.zeta_val_neg_one
  even a := by simp [S.even]
  affine_transform a n := by simp only [S.affine_transform]; ring
  taylor_product_expansion := S.taylor_product_expansion.imp fun s R a b c d y e => by
    have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
    simp only [Finset.mul_sum] at this
    refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))
lemma structure_rescale_k (k : ℤ) (S : graded_system (k * h) ζ u) :
    graded_system h (fun n => ζ (k ^ 2 * n)) (fun a => u (k • a)) where
  z0 := by simp [S.z0]
  add_le_pow_succ a b := by rw [mul_add, S.add_le_pow_succ]
  zeta_val_neg_one := by rw [← S.zeta_val_neg_one]; congr 1; ring
  even a := by rw [smul_neg, S.even]
  affine_transform a n := by
    have : k • (a + (2 * h) • n) = k • a + (2 * (k * h)) • n := by module
    rw [this, S.affine_transform, symplectic_form_smul_right_valuation_gauss_sum_transcendence]; congr 2; ring
  taylor_product_expansion := S.taylor_product_expansion.imp fun s R a b c d y e => by
    have e' : k • a + k • b + k • c + k • d + (2 : ℤ) • (k • y) = 0 := by
      have := congrArg (fun t => k • t) e
      simp only [smul_zero] at this
      rw [← this]; module
    rw [R _ _ _ _ _ e']
    refine Finset.sum_congr rfl fun m _ => ?_
    have q : ∀ x : finite_index_full_lattice g, k • x + k • y + (k * h) • subfield_bounded_by_D_w m = k • (x + y + h • subfield_bounded_by_D_w m) := fun x => by module
    rw [q, q, q, q, symplectic_form_smul_left_valuation_gauss_sum_transcendence]; congr 2; ring
lemma rescale_k (k : ℤ) (H : injective_family_def (k * h) u) : injective_family_def h (fun a => u (k • a)) := fun a => by
  obtain ⟨m, hm⟩ := H (k • a)
  refine ⟨m, ?_⟩
  have : k • (a + h • m) = k • a + (k * h) • m := by module
  simpa only [this] using hm
end ring

lemma periodic_function_finite_range {α : Type} (f : finite_index_full_lattice g → α) {N : ℤ} (hN : N ≠ 0) (hf : ∀ a n, f (a + N • n) = f a) :
    (Set.range f).Finite := by
  refine ((Set.finite_Icc (0 : finite_index_full_lattice g) fun _ => |N|).image f).subset ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨fun i => a i % N, ⟨fun i => Int.emod_nonneg _ hN, fun i => (Int.emod_lt_abs _ hN).le⟩, ?_⟩
  rw [← hf _ fun i => a i / N]
  congr 1; ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Int.emod_add_mul_ediv _ _
lemma valuation_bounded_on_theta_orbit {α : Type} [LinearOrder α] (f : finite_index_full_lattice g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_max_image _ id (periodic_function_finite_range f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩
lemma periodic_function_attains_min {α : Type} [LinearOrder α] (f : finite_index_full_lattice g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f a ≤ f b := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_min_image _ id (periodic_function_finite_range f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩

lemma fg_submodule_in_ideal_implies_in_H {Q ι : Type} [AddCommGroup Q] (p : ι → Q) (hf : (Set.range p).Finite)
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

structure quadratic_form_pair_valuation_gauss_sum_transcendence (h : ℤ) (φ ψ : finite_index_full_lattice g → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  taylor_product_expansion : ∀ a b c d y : finite_index_full_lattice g, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : finite_index_full_lattice g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • m) * φ (b + y + h • m) * φ (c + y + h • m) * φ (d + y + h • m)
  le : ∀ a m, φ (a + h • m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • m) = ψ a
variable {h l : ℤ} {φ ψ : finite_index_full_lattice g → Γ}

lemma quadratic_form_pair_valuation_gauss_sum_transcendence.le_of_eq_translate (T : quadratic_form_pair_valuation_gauss_sum_transcendence h φ ψ) (a b m : finite_index_full_lattice g) (e : b = a + h • m) : φ b ≤ ψ a := e ▸ T.le a m
lemma quadratic_form_pair_valuation_gauss_sum_transcendence.le_of_eq_negate_translate (T : quadratic_form_pair_valuation_gauss_sum_transcendence h φ ψ) (a b m : finite_index_full_lattice g) (e : b = -(a + h • m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma quadratic_form_pair_valuation_gauss_sum_transcendence.affine_transform (T : quadratic_form_pair_valuation_gauss_sum_transcendence h φ ψ) (a n : finite_index_full_lattice g) : ψ (a + h • n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • n)
    rw [← hm]; exact T.le_of_eq_translate _ _ (n + m) (by module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.le_of_eq_translate _ _ (m - n) (by module)

lemma quadratic_form_pair_valuation_gauss_sum_transcendence.psi_product_lower_bound (T : quadratic_form_pair_valuation_gauss_sum_transcendence (2 * l) φ ψ) (X Y : finite_index_full_lattice g) :
    ∃ s : finite_index_full_lattice g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 ≤ (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨rho_inv_mul_eq_one, h2⟩ := T.ex (X - Y)
  obtain ⟨implication_chain_14, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + rho_inv_mul_eq_one + (2 : ℤ) • implication_chain_14 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.taylor_product_expansion (X + Y + (2 * l) • m1) (X - Y + (2 * l) • rho_inv_mul_eq_one) (0 + (2 * l) • implication_chain_14)
    (0 + (2 * l) • implication_chain_14) (-X - l • s) (by rw [hs]; module)
  rw [h1, h2, h3] at hm
  refine ⟨s, hm.trans ?_⟩
  have e1 := T.le_of_eq_translate (Y + l • s) (X + Y + (2 * l) • m1 + (-X - l • s) + (2 * l) • m) (m1 + m - s) (by module)
  have e2 := T.le_of_eq_negate_translate (Y + l • s) (X - Y + (2 * l) • rho_inv_mul_eq_one + (-X - l • s) + (2 * l) • m) (-rho_inv_mul_eq_one - m) (by module)
  have phi_preserves_sum_condition := T.le_of_eq_negate_translate (X + l • s) (0 + (2 * l) • implication_chain_14 + (-X - l • s) + (2 * l) • m) (-implication_chain_14 - m) (by module)
  calc _ ≤ ψ (Y + l • s) * ψ (Y + l • s) * ψ (X + l • s) * ψ (X + l • s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) phi_preserves_sum_condition) phi_preserves_sum_condition
    _ = _ := by rw [sq]; ac_rfl
lemma quadratic_form_pair_valuation_gauss_sum_transcendence.psi_product_upper_bound (T : quadratic_form_pair_valuation_gauss_sum_transcendence (2 * l) φ ψ) (X Y s : finite_index_full_lattice g) :
    (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • s)
  obtain ⟨real_combined_power_bound, h2⟩ := T.ex (Y + l • s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • s + (2 * l) • n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • s + (2 * l) • real_combined_power_bound := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.taylor_product_expansion p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.le_of_eq_translate 0 (p + -p + (2 * l) • m) m (by module)
  have e2 := T.le_of_eq_negate_translate (X - Y) (q + -p + (2 * l) • m) (n1 - real_combined_power_bound - m) (by rw [hp, hq]; module)
  have phi_preserves_sum_condition := T.le_of_eq_negate_translate (X + Y) (-q + -p + (2 * l) • m) (s + n1 + real_combined_power_bound - m) (by rw [hp, hq]; module)
  calc _ = ψ (X + l • s) * ψ (X + l • s) * ψ (Y + l • s) * ψ (Y + l • s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2) phi_preserves_sum_condition
    _ = _ := by ac_rfl
lemma quadratic_form_pair_valuation_gauss_sum_transcendence.theta_function_term_theta_series_analytic_framework (T : quadratic_form_pair_valuation_gauss_sum_transcendence (2 * l) φ ψ) (X Y : finite_index_full_lattice g) :
    ∃ s : finite_index_full_lattice g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨s, hs⟩ := T.psi_product_lower_bound X Y
  exact ⟨s, le_antisymm hs (T.psi_product_upper_bound X Y s)⟩

lemma quadratic_form_pair_valuation_gauss_sum_transcendence.odd_power_in_subgroup (T : quadratic_form_pair_valuation_gauss_sum_transcendence (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) (H : Subgroup Γˣ)
    (hc : ∀ c, Units.mk0 _ (h0 (l • c)) ∈ H) : ∃ D : ℕ, Odd D ∧ ∀ a, Units.mk0 _ (h0 a) ^ D ∈ H := by
  obtain ⟨k, hk⟩ := hl
  let p : finite_index_full_lattice g → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (h0 a))
  have p1 : ∀ c, p (l • c) = 1 := fun c => (QuotientGroup.eq_one_iff _).2 (hc c)
  have p0 : p 0 = 1 := by simpa using p1 0
  obtain ⟨D, hD, hp⟩ := fg_submodule_in_ideal_implies_in_H (fun a => Additive.ofMul (p a))
    (periodic_function_finite_range _ (N := 2 * l) (by omega) fun a n => by simp only [p, T.affine_transform]) fun a => by
      obtain ⟨s, hs⟩ := T.theta_function_term_theta_series_analytic_framework ((-k) • a + l • a) ((-k) • a)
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
  obtain ⟨D, hD, hp⟩ := T.odd_power_in_subgroup hl h0 ((Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)) fun c => by
    obtain ⟨n, hn⟩ := hc c
    exact ⟨n, by ext; simpa using hn.symm⟩
  refine ⟨D, hD, fun a => ?_⟩
  obtain ⟨k, hk⟩ := hp a
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]; simpa using this.symm

lemma quadratic_form_pair_valuation_gauss_sum_transcendence.support_constraint (T : quadratic_form_pair_valuation_gauss_sum_transcendence (2 * l) φ ψ) (hl : l ≠ 0) (h0 : ∀ a, ψ a ≠ 0) (hc : ∀ c, ψ (l • c) = 1)
    (a : finite_index_full_lattice g) : ψ a = 1 := by
  have z : ψ 0 = 1 := by simpa using hc 0
  have up : ∀ a, ψ a ≤ 1 := by
    obtain ⟨b, hb⟩ := valuation_bounded_on_theta_orbit ψ (N := 2 * l) (by omega) T.affine_transform
    have := T.psi_product_upper_bound b b 0
    rw [smul_zero, add_zero, sub_self, z, mul_one, mul_one, mul_one] at this
    have h3 : ψ b ^ 3 * ψ b ≤ 1 * ψ b := by
      rw [one_mul]; refine le_trans (le_of_eq ?_) (this.trans (hb _)); rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 b))
    exact fun a => (hb a).trans ((pow_le_one_iff_of_nonneg zero_le' (by norm_num)).1 h4)
  have key : ∀ a, ∃ s, ∀ s', ψ (a + l • s') ≤ ψ (a + l • s) := fun a =>
    valuation_bounded_on_theta_orbit (fun s => ψ (a + l • s)) (N := 2) (by norm_num) fun s n => by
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
    have phi_preserves_sum_condition : b + l • s (b + b) + l • r = b + l • (s (b + b) + r) := by module
    rw [e1, e2, phi_preserves_sum_condition, hc, z, mul_one, mul_one, mul_one] at hr
    have h3 : 1 * ψ (b + l • s b) ≤ ψ (b + l • s b) ^ 3 * ψ (b + l • s b) := by
      rw [one_mul]
      refine ((hb _).trans hr).trans (le_trans (pow_le_pow_left₀ zero_le' (mul_le_mul' (hs _ _) (hs _ _)) 2)
        (le_of_eq ?_))
      rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 _))
    exact (one_le_pow_iff_of_nonneg zero_le' (by norm_num)).1 h4
  have h1 : ψ (a + l • s a) = 1 := le_antisymm (up _) (hb1.trans (hb a))
  have := T.psi_product_upper_bound (a + l • s a) (l • s a) 0
  rw [smul_zero, add_zero, add_zero, h1, hc, z, add_sub_cancel_right] at this
  refine le_antisymm (up a) ?_
  simp only [mul_one, one_pow] at this
  exact this.trans (mul_le_of_le_one_left' (up _))
end trop

end matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence
