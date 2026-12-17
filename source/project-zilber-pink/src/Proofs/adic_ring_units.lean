import Proofs.adic_completeness_polynomial

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.galois_root_adjoin
open MvPowerSeries

theorem adic_complete_unit_from_prime {B : Type} [CommRing B] {z : B} (h : IsAdicComplete (Ideal.span {z}) B) {p m : ℕ} (hp : p.Prime) (d : z ∣ p)
    (c : ¬ p ∣ m) : IsUnit (m : B) := by
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 c)).intCast (R := B)
  rw [Int.cast_natCast, Int.cast_natCast] at e
  exact isUnit_of_mul_isUnit_right (isUnit_add_mem_ideal h (x := b * m) isUnit_one (by rw [← e, sub_add_cancel_right, dvd_neg]; exact d.mul_left a))
variable {p : ℕ} {e : Loc p}
theorem not_unit_iff_dvd (wt : loc_global_hypotheses) (c : e.W) : ¬ IsUnit c ↔ (p : e.W) ∣ c := by
  obtain ⟨-, h, q⟩ := (wt.2 p e).1
  rw [show (⟨e.ϖ.1, h⟩ : e.W) = p from Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm)] at q
  rw [← Ideal.mem_span_singleton, ← q]; rfl
theorem unit_of_not_dvd (wt : loc_global_hypotheses) (c : e.W) (h : ¬ (p : e.W) ∣ c) : IsUnit c := not_not.1 (mt (not_unit_iff_dvd wt c).1 h)
variable (r : PerfectoidData e) {d j : ℕ} {y : r.O}
def psi_alpha (d : ℕ) : r.O := p * r.τ⁻¹.1 ^ d
theorem pi_pow_mul_tau_pow_identity (d k : ℕ) : psi_alpha r (d + k) * r.τ.1 ^ k = psi_alpha r d := by
  rw [psi_alpha, psi_alpha, pow_add, mul_assoc, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
theorem up (d : ℕ) : psi_alpha r d * r.τ.1 ^ d = p := by rw [psi_alpha, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
theorem coefficient_true_branch (d : ℕ) : ∃ θ : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) →+* r.O, (∀ s F, θ (C s + X 0 * F) = r.ι s + psi_alpha r d * θ F) ∧ r.A d = θ.range :=
  let ⟨θ, a, b, c⟩ := r.mem d; ⟨θ, fun s F => by rw [map_add, map_mul, b, ← a]; rfl, c⟩
theorem mem_A_of (d : ℕ) (s) : r.ι s ∈ r.A d := let ⟨_, a, b⟩ := coefficient_true_branch r d; b ▸ ⟨_, (a s 0).trans (by simp)⟩
theorem pi_pow_mem_A (d : ℕ) : psi_alpha r d ∈ r.A d := let ⟨_, a, b⟩ := coefficient_true_branch r d; b ▸ ⟨_, (a 0 1).trans (by simp)⟩
theorem tau_pow_mem_A (d k : ℕ) : r.τ.1 ^ k ∈ r.A d := pow_mem (r.nat_poly_bound_growth_bound_predicates.2.2 ▸ mem_A_of r d _) k
theorem bound_witness (h : y ∈ r.A d) : ∃ s, ∃ y' ∈ r.A d, y = r.ι s + psi_alpha r d * y' := by
  obtain ⟨θ, a, b⟩ := coefficient_true_branch r d
  rw [b] at h ⊢
  obtain ⟨F, rfl⟩ := h
  obtain ⟨F', q⟩ := decomposition_of_identity F
  exact ⟨_, _, ⟨F', rfl⟩, (congrArg θ q).trans (a _ _)⟩
theorem threshold_select_pair (T : Set r.O) (h : ∀ y ∈ T, ∃ s, ∃ y' ∈ T, y = r.ι s + psi_alpha r d * y') (m : y ∈ T) : y ∈ r.A d := by
  obtain ⟨θ, a, b⟩ := coefficient_true_branch r d
  choose s n hn q using h
  let iterate_99 : T → T := fun y => ⟨n y y.2, hn y y.2⟩
  let F : T → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) := fun y m => s _ (iterate_99^[m 0] y).2
  have cf : ∀ y k, coeff (Finsupp.single 0 k) (F y) = s _ (iterate_99^[k] y).2 := fun y k =>
    congrArg (fun k => s _ (iterate_99^[k] y).2) (Finsupp.single_eq_same (a := (0 : Fin 1)) (b := k))
  have lift_upper_half_plane : ∀ y, F y = C (s _ y.2) + X 0 * F (iterate_99 y) := fun y => MvPowerSeries.ext fun m => by
    rw [show m = Finsupp.single 0 (m 0) from Finsupp.unique_single m, cf]
    rcases m 0 with _ | k
    · simp
    · rw [shift, cf]; rfl
  exact b ▸ ⟨F ⟨y, m⟩, (sub_eq_zero.1 (determinant_of_identity_is_zero r.local_ring_lift_condition.1.2 (fun y : T => y.1 - θ (F y)) (fun y => ⟨r.τ⁻¹.1 ^ d, iterate_99 y, by
    have := q _ y.2
    rw [lift_upper_half_plane y, a]
    linear_combination (norm := (rw [psi_alpha]; ring1)) this⟩) ⟨y, m⟩)).symm⟩
theorem mono : Monotone r.A := fun d d' l y => threshold_select_pair r (r.A d) fun y h => by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨s, y', a, b⟩ := bound_witness r h
  exact ⟨s, _, mul_mem (tau_pow_mem_A r d k) a, by rw [← mul_assoc, pi_pow_mul_tau_pow_identity, b]⟩
include r in
theorem convex_set_univ (embed_to_r_vector : power_series_ring_properties) (B : Type) [CommRing B] {z : B} (h : IsAdicComplete (Ideal.span {z}) B) (f : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W →+* B) :
    ∃ g : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W) →+* B, ∀ s F, g (C s + X 0 * F) = f s + z * g F := by
  have a := embed_to_r_vector p 1 e.W e.sigma_on_W e.v.hp.1 r.nat_poly_bound_growth_bound_predicates.1.1 r.nat_poly_bound_growth_bound_predicates.1.2.1
  obtain ⟨g, ⟨b, c⟩, -⟩ := (embed_to_r_vector p 1 _ r.φ₁ e.v.hp.1 a.2.2.1 (a.2.1 _ r.nat_poly_bound_growth_bound_predicates.1)).2.2.2.2.1 B _ h f (fun _ => z)
    fun _ => Ideal.mem_span_singleton_self z
  exact ⟨g, fun s F => by rw [map_add, map_mul, c, ← b]; rfl⟩
theorem mem_A_zero_iff (embed_to_r_vector : power_series_ring_properties) (h : y ∈ r.A 0) : ∃ s, y = r.ι s := by
  obtain ⟨θ, a, b⟩ := coefficient_true_branch r 0
  obtain ⟨g, c⟩ := convex_set_univ r embed_to_r_vector _ (embed_to_r_vector p 1 e.W e.sigma_on_W e.v.hp.1 r.nat_poly_bound_growth_bound_predicates.1.1 r.nat_poly_bound_growth_bound_predicates.1.2.1).2.2.1.2 (RingHom.id _)
  obtain ⟨F, rfl⟩ := b.le h
  refine ⟨g F, sub_eq_zero.1 (determinant_of_identity_is_zero r.local_ring_lift_condition.1.2 (fun F => θ F - r.ι (g F)) (fun F => ?_) F)⟩
  obtain ⟨F', q⟩ := decomposition_of_identity F
  exact ⟨1, F', by rw [q, a, c, map_add, map_mul, map_natCast, psi_alpha, RingHom.id_apply]; ring⟩
theorem combined_param (d : ℕ) : IsAdicComplete (Ideal.span {(⟨psi_alpha r d, pi_pow_mem_A r d⟩ : r.A d)}) (r.A d) where
  haus' x h := Subtype.ext (krull_intersection_zero r.local_ring_lift_condition.1.2 fun n => (pow_dvd_pow_of_dvd (Dvd.intro _ rfl : (p : r.O) ∣ psi_alpha r d) n).trans (by
    simpa using map_dvd (r.A d).subtype ((finrank_dim_modular_inequality n x 0).1 (h n))))
  toIsPrecomplete := by
    obtain ⟨θ, -, a, b⟩ := r.mem d
    letI := (θ.codRestrict (r.A d) fun F => b.ge ⟨F, rfl⟩).toAlgebra
    have sj : Function.Surjective (Algebra.linearMap (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W)) (r.A d)) := fun y => (b.le y.2).imp fun _ => Subtype.ext
    have := (IsPrecomplete.map_algebraMap_iff (S := r.A d)).2 ((AdicCompletion.of_surjective_iff (M := r.A d)
      (I := Ideal.span (Set.range (X : _ → diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 (diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W))))).1 fun x => by
        obtain ⟨x, rfl⟩ := AdicCompletion.map_surjective _ sj x
        obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective _ _ x
        exact ⟨_, rfl⟩)
    rwa [Set.range_unique, Ideal.map_span, Set.image_singleton, show algebraMap _ (r.A d) (X default) = ⟨psi_alpha r d, pi_pow_mem_A r d⟩ from
      Subtype.ext a] at this
theorem unit_of_not_dvd_O (h : ¬ (p : r.O) ∣ y) : IsUnit y := by
  obtain ⟨z, i, a, b⟩ := r.local_ring_lift_condition.2.2.1.exists_inv (mt Ideal.mem_span_singleton.1 h)
  exact isUnit_of_mul_isUnit_right (isUnit_add_mem_ideal r.local_ring_lift_condition.1.2 (x := z * y) isUnit_one (by
    rw [← b, sub_add_cancel_left, dvd_neg]; exact Ideal.mem_span_singleton.1 a))
theorem nonunit_iff_valuation_lt_one (h : IsUnit y) : ¬ (p : r.O) ∣ y := fun d =>
  r.local_ring_lift_condition.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton.2 d) h)
theorem bounded_factorial_instance (h : y ≠ 0) : ∃ a v, y = (p : r.O) ^ a * v ∧ ¬ (p : r.O) ∣ v :=
  ⟨_, FiniteMultiplicity.exists_eq_pow_mul_and_not_dvd (by_contra fun n => h (krull_intersection_zero r.local_ring_lift_condition.1.2 (FiniteMultiplicity.not_iff_forall.1 n)))⟩
theorem at_4 (h : y ≠ 0) : IsRegular y := let ⟨a, _, b, c⟩ := bounded_factorial_instance r h; b ▸ (r.local_ring_lift_condition.1.1.pow a).mul (unit_of_not_dvd_O r c).isRegular
theorem affine_set : IsDomain r.O :=
  have : Nontrivial r.O := ⟨1, 0, fun q => nonunit_iff_valuation_lt_one r isUnit_one (q ▸ dvd_zero _)⟩
  have : NoZeroDivisors r.O := ⟨fun {a b} q => or_iff_not_imp_left.2 fun n => (at_4 r n).left (q.trans (mul_zero a).symm)⟩
  NoZeroDivisors.to_isDomain _
theorem valuation_ring_char_zero : CharZero r.O := charZero_of_inj_zero fun n q => by_contra fun n0 => by
  have := affine_set r
  obtain ⟨k, m, c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p e.v.hp.1.ne_one
  rw [Nat.cast_mul, Nat.cast_pow] at q
  exact ((r.local_ring_lift_condition.1.1.pow k).mul (adic_complete_unit_from_prime r.local_ring_lift_condition.1.2 e.v.hp.1 dvd_rfl c).isRegular).ne_zero q
theorem approximation_by_tau (y : r.O) : ∃ j s, (p : r.O) ∣ r.τ.1 ^ j * y - r.ι s := by
  obtain ⟨j, f, q⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries (IsLocalRing.ResidueField e.W)) (r.ρ y)
  exact ⟨j, (r.res.2.2.2 _).1 ⟨f, q.symm.trans (by
    rw [map_mul, map_pow, r.res.2.2.1, ← HahnSeries.ofPowerSeries_X, mul_comm]; rfl)⟩⟩
theorem theta_image_set {s z} (h : r.ι s = p * z) : ∃ s', z = r.ι s' := by
  obtain ⟨s', rfl⟩ := r.local_ring_lift_condition.2.2.2 s ⟨z, h⟩
  exact ⟨s', (r.local_ring_lift_condition.1.1.left (by simpa only [map_mul, map_natCast] using h)).symm⟩
theorem pair_well_formed {v : diophantine_approximation_data_diophantine_homogeneous_fraction_bounds 1 e.W} (h : IsUnit v) (m : y ∈ r.A d) : ∃ w : (r.A d)ˣ, w.1.1 = r.ι v + psi_alpha r d * y :=
  (isUnit_add_mem_ideal (combined_param r d) (x := ⟨_, add_mem (mem_A_of r d v) (mul_mem (pi_pow_mem_A r d) m)⟩) (h.map (r.ι.codRestrict _ (mem_A_of r d)))
    ⟨⟨y, m⟩, Subtype.ext (add_sub_cancel_left _ _)⟩).imp fun _ => congrArg Subtype.val
theorem p_independent_element_in_units (wt : loc_global_hypotheses) (m : y ∈ r.A d) (h : ¬ (p : r.O) ∣ y) : ∃ i, ∃ w : (r.A (d + i))ˣ, y = r.τ.1 ^ i * w.1.1 := by
  obtain ⟨s, z, a, rfl⟩ := bound_witness r m
  obtain ⟨i, v, s', u, rfl⟩ := polynomial_weierstrass_preparation (unit_of_not_dvd wt) (s := s) fun q => h (dvd_add (by simpa only [map_natCast] using map_dvd r.ι q)
    ((Dvd.intro _ rfl : (p : r.O) ∣ psi_alpha r d).mul_right z))
  obtain ⟨w, q⟩ := pair_well_formed r u (add_mem (mul_mem (tau_pow_mem_A r (d + i) d) (mem_A_of r _ s')) (mono r le_self_add a))
  refine ⟨i, w, ?_⟩
  rw [q, map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.nat_poly_bound_growth_bound_predicates.2.2, ← up r d, ← pi_pow_mul_tau_pow_identity r d i]
  ring
def cluster_set_def (B : ℕ → Subring r.O) (m : Monotone B) (t : ∀ d, r.A d ≤ B d) : Subring r.O where
  carrier := {y | ∃ d j, r.τ.1 ^ j * y ∈ B d}
  mul_mem' := fun ⟨d, j, a⟩ ⟨d', j', b⟩ => ⟨d + d', j + j', by
    rw [pow_add, mul_mul_mul_comm]; exact mul_mem (m le_self_add a) (m le_add_self b)⟩
  one_mem' := ⟨0, 0, by simp⟩
  add_mem' := fun {x y} ⟨d, j, a⟩ ⟨d', j', b⟩ => ⟨d + d', j + j', by
    rw [show r.τ.1 ^ (j + j') * (x + y) = r.τ.1 ^ j' * (r.τ.1 ^ j * x) + r.τ.1 ^ j * (r.τ.1 ^ j' * y) by ring]
    exact add_mem (mul_mem (t _ (tau_pow_mem_A r _ _)) (m le_self_add a)) (mul_mem (t _ (tau_pow_mem_A r _ _)) (m le_add_self b))⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := fun ⟨d, j, a⟩ => ⟨d, j, by rw [mul_neg]; exact neg_mem a⟩
def localization_at_prime_derivation_existence_localization : Subring r.O := cluster_set_def r r.A (mono r) fun _ => le_rfl
theorem bounded_denominator_closed_under_p (a : ℕ) (h : (p : r.O) ^ a * y ∈ localization_at_prime_derivation_existence_localization r) : y ∈ localization_at_prime_derivation_existence_localization r := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    obtain ⟨d, j, h⟩ := h
    obtain ⟨s, z, m, q⟩ := bound_witness r h
    obtain ⟨s', t⟩ := theta_image_set r (s := s) (z := r.τ.1 ^ j * (p ^ a * y) - r.τ⁻¹.1 ^ d * z) (by
      linear_combination (norm := (rw [psi_alpha]; ring1)) -q)
    refine ih ⟨d, d + j, ?_⟩
    rw [pow_add, mul_assoc, sub_eq_iff_eq_add.1 t, mul_add, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    exact add_mem (mul_mem (tau_pow_mem_A r d d) (mem_A_of r d _)) m
theorem unit_inverse_in_bounded_subring (wt : loc_global_hypotheses) (m : y ∈ localization_at_prime_derivation_existence_localization r) (h : IsUnit y) : ∃ w ∈ localization_at_prime_derivation_existence_localization r, w * y = 1 := by
  obtain ⟨d, j, m⟩ := m
  obtain ⟨i, w, q⟩ := p_independent_element_in_units r wt m (nonunit_iff_valuation_lt_one r ((r.τ.isUnit.pow j).mul h))
  obtain ⟨z, t⟩ := h.exists_left_inv
  have : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  exact ⟨z, ⟨d + i, i, (show r.τ.1 ^ i * z = r.τ.1 ^ j * w⁻¹.1.1 by
    linear_combination -(z * w⁻¹.1.1) * q + r.τ.1 ^ j * w⁻¹.1.1 * t - r.τ.1 ^ i * z * this) ▸ mul_mem (tau_pow_mem_A r _ j) w⁻¹.1.2⟩, t⟩
theorem exp_ad_in_closure (k : ℕ) (y : r.O) : ∃ y₀ ∈ localization_at_prime_derivation_existence_localization r, ∃ w, y = y₀ + p ^ k * w := by
  induction k with
  | zero => exact ⟨0, zero_mem _, y, by simp⟩
  | succ k ih =>
    obtain ⟨y₀, m, w, rfl⟩ := ih
    obtain ⟨j, s, z, q⟩ := approximation_by_tau r w
    refine ⟨y₀ + p ^ k * (w - psi_alpha r j * z), add_mem m (mul_mem (pow_mem (natCast_mem _ p) k) ⟨0, j, ?_⟩), r.τ⁻¹.1 ^ j * z, by
      rw [psi_alpha]; ring⟩
    exact (show r.τ.1 ^ j * (w - psi_alpha r j * z) = r.ι s by linear_combination q - z * up r j) ▸ mem_A_of r 0 s
theorem coordinate_in_W_one {α β : r.O} (a : α ∈ localization_at_prime_derivation_existence_localization r) (b : β ∈ localization_at_prime_derivation_existence_localization r ⊔ Subring.closure {y}) (q : y = α + p * β) : y ∈ localization_at_prime_derivation_existence_localization r := by
  obtain ⟨d₀, j, a⟩ := a
  let B : ℕ → Subring r.O := fun d => r.A d ⊔ Subring.closure {r.τ.1 ^ j * y}
  have power_bound_formula : Monotone B := fun _ _ l => sup_le_sup_right (mono r l) _
  have mem_bot_filter : ∀ d, r.A d ≤ B d := fun _ => le_sup_left
  have Y_function_t_eq_s_plus_one : ∀ d, r.τ.1 ^ j * y ∈ B d := fun _ => le_sup_right (α := Subring r.O) (Subring.subset_closure rfl)
  obtain ⟨d₁, J, b⟩ := (sup_le (c := cluster_set_def r B power_bound_formula mem_bot_filter) (fun _ ⟨d, i, h⟩ => ⟨d, i, mem_bot_filter d h⟩)
    (Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨0, j, Y_function_t_eq_s_plus_one 0⟩))) b
  generalize hd : d₀ + d₁ + J = d
  let Z : Subring r.O := {
    carrier := {x | ∃ a ∈ r.A d, ∃ z ∈ B d, x = a + psi_alpha r d * z}
    mul_mem' := by
      rintro _ _ ⟨a, m, z, n, rfl⟩ ⟨a', m', z', n', rfl⟩
      exact ⟨_, mul_mem m m', _, add_mem (add_mem (mul_mem (mem_bot_filter d m) n') (mul_mem n (mem_bot_filter d m')))
        (mul_mem (mem_bot_filter d (pi_pow_mem_A r d)) (mul_mem n n')), by ring⟩
    one_mem' := ⟨1, one_mem _, 0, zero_mem _, by simp⟩
    add_mem' := by
      rintro _ _ ⟨a, m, z, n, rfl⟩ ⟨a', m', z', n', rfl⟩
      exact ⟨_, add_mem m m', _, add_mem n n', by ring⟩
    zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    neg_mem' := by
      rintro _ ⟨a, m, z, n, rfl⟩
      exact ⟨_, neg_mem m, _, neg_mem n, by ring⟩ }
  have le : B d ≤ Z := sup_le (fun x m => ⟨x, m, 0, zero_mem _, by simp⟩) (Subring.closure_le.2 (Set.singleton_subset_iff.2
    ⟨_, mono r (by omega) a, _, mul_mem (mem_bot_filter d (tau_pow_mem_A r d (d₀ + d₁ + j))) (power_bound_formula (by omega) b), by
      have := up r d
      rw [← hd] at this ⊢
      linear_combination r.τ.1 ^ j * q - r.τ.1 ^ j * β * this⟩))
  refine ⟨d, j, threshold_select_pair r (B d) (fun x m => ?_) (Y_function_t_eq_s_plus_one d)⟩
  obtain ⟨a, k, z, n, rfl⟩ := le m
  obtain ⟨s, a', m', rfl⟩ := bound_witness r k
  exact ⟨s, _, add_mem (mem_bot_filter d m') n, by ring⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.galois_root_adjoin
