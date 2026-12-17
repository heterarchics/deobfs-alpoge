import Proofs.adic_ring_units

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.galois_root_adjoin
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : PerfectoidData e) {d j : ℕ} {y : r.O}

theorem divisibility_from_valuation_order {a b : e.w.V} (h : e.v.ν b.1 ≤ e.v.ν a.1) (a0 : a.1 ≠ 0) : a ∣ b :=
  ⟨⟨b.1 / a.1, (e.valuation_power_set_bound _).2 (by rw [map_div₀]; exact div_le_one_of_le₀ h (e.v.ν.nonneg _))⟩, Subtype.ext (mul_div_cancel₀ _ a0).symm⟩
theorem complex_coeq_id : ((p : e.w.V) : ℂ) = p := map_natCast e.w.V.subtype p
theorem p_inverse_properties : 0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ < 1 ∧ e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ :=
  ⟨inv_pos.2 (Nat.cast_pos.2 e.v.hp.1.pos), inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 e.v.hp.1.one_lt), complex_coeq_id (e := e) ▸ e.v.hp.2⟩
theorem base_exp_two_b_pow_b (wt : loc_global_hypotheses) {z : e.w.V} (l : e.v.ν z.1 < 1) : IsAdicComplete (Ideal.span {z}) e.w.V := by
  by_cases z0 : z = 0
  · rw [z0, Ideal.span_singleton_zero]; infer_instance
  have k : ∀ a b : e.w.V, a ≠ 0 → e.v.ν b.1 < 1 → ∃ N, a ∣ b ^ (N + 1) := fun a b a0 l => by
    have a1 : a.1 ≠ 0 := fun q => a0 (Subtype.ext q)
    obtain ⟨N, h⟩ := exists_pow_lt_of_lt_one (e.v.ν.pos a1) l
    exact ⟨N, (divisibility_from_valuation_order (b := b ^ N) ((map_pow e.v.ν b.1 N).trans_le h.le) a1).trans (pow_dvd_pow _ N.le_succ)⟩
  obtain ⟨N, a⟩ := k p z (wt.2 p e).2.2.1.1.ne_zero l
  obtain ⟨M, b⟩ := k z p z0 ((p_inverse_properties (e := e)).2.2.trans_lt (p_inverse_properties (e := e)).2.1)
  exact swap (wt.2 p e).2.2.1.2 a b
theorem exists_evaluation_map (embed_to_r_vector : power_series_ring_properties) (wt : loc_global_hypotheses) (t : e.w.V) (l : e.v.ν t.1 < 1) (l' : (p : ℝ)⁻¹ < e.v.ν t.1 ^ d) : ∃ ev, r.set_indicator_representation d t ev := by
  obtain ⟨a0, a1, a2⟩ := p_inverse_properties (e := e)
  have t1 : e.v.ν (t ^ d : e.w.V) = e.v.ν t.1 ^ d := map_pow e.v.ν t.1 d
  obtain ⟨υ, q⟩ := divisibility_from_valuation_order (a := t ^ d) (b := p) (a2.trans_le (l'.le.trans_eq t1.symm)) (e.v.ν.pos_iff.1 (t1 ▸ a0.trans l'))
  have u1 : e.v.ν υ.1 < 1 := lt_of_mul_lt_mul_left (a := e.v.ν t.1 ^ d) (by
    rw [mul_one, ← t1, ← map_mul]; exact ((congrArg (fun x : e.w.V => e.v.ν x.1) q).symm.trans a2).trans_lt (t1 ▸ l')) (a0.trans l').le
  obtain ⟨f, ⟨f1, f2⟩, -⟩ := (embed_to_r_vector p 1 e.W e.sigma_on_W e.v.hp.1 r.nat_poly_bound_growth_bound_predicates.1.1 r.nat_poly_bound_growth_bound_predicates.1.2.1).2.2.2.2.1 _ _ (base_exp_two_b_pow_b wt l) e.ι (fun _ => t)
    fun _ => Ideal.mem_span_singleton_self t
  obtain ⟨g, hg⟩ := convex_set_univ r embed_to_r_vector _ (base_exp_two_b_pow_b wt u1) f
  obtain ⟨θ, a, b⟩ := coefficient_true_branch r d
  have c : ∀ s, θ (C s) = r.ι s ∧ g (C s) = f s := fun s => ⟨by simpa using a s 0, by simpa using hg s 0⟩
  let θ' := θ.codRestrict (r.A d) fun F => b.ge ⟨F, rfl⟩
  have sj : Function.Surjective θ' := fun y => (b.le y.2).imp fun _ => Subtype.ext
  have le : RingHom.ker θ' ≤ RingHom.ker g := fun F m => determinant_of_identity_is_zero (base_exp_two_b_pow_b wt u1) (fun F : {F // θ F = 0} => g F) (fun ⟨F, m⟩ => by
    obtain ⟨F', w⟩ := decomposition_of_identity F
    rw [w, a] at m
    obtain ⟨s, k⟩ := r.local_ring_lift_condition.2.2.2 (constantCoeff F) ⟨-(r.τ⁻¹.1 ^ d * θ F'), by linear_combination (norm := (rw [psi_alpha]; ring1)) m⟩
    refine ⟨1, ⟨F' + C (X 0 ^ d * s), (r.local_ring_lift_condition.1.1.mul (r.τ⁻¹.isUnit.pow d).isRegular).left ?_⟩, ?_⟩
    · change psi_alpha r d * _ = psi_alpha r d * 0
      rw [k, map_mul, map_natCast] at m
      rw [map_add, (c _).1, map_mul, map_pow, ← r.nat_poly_bound_growth_bound_predicates.2.2]
      linear_combination m + r.ι s * up r d
    · change g F = υ * 1 * g (F' + C (X 0 ^ d * s))
      rw [w, hg, k, map_add, (c _).2, map_mul, map_mul, map_pow, f2, map_natCast, q]
      ring) ⟨F, congrArg Subtype.val m⟩
  have v : ∀ s h, θ'.liftOfRightInverse _ (Function.rightInverse_surjInv sj) ⟨g, le⟩ ⟨r.ι s, h⟩ = f s := fun s h =>
    (congrArg _ (Subtype.ext (c s).1.symm)).trans ((θ'.liftOfRightInverse_comp_apply _ _ ⟨g, le⟩ (C s)).trans (c s).2)
  exact ⟨_, l, l', fun x h => (v _ h).trans (RingHom.congr_fun f1 x),
    fun h => (congrArg _ (Subtype.ext r.nat_poly_bound_growth_bound_predicates.2.2)).trans ((v _ (mem_A_of r d _)).trans (f2 0))⟩
theorem inst_mem_setOf (embed_to_r_vector : power_series_ring_properties) (wt : loc_global_hypotheses) (y : r.A d) (h : ∀ t ev, r.set_indicator_representation d t ev → ev y = 0) : y = 0 := by_contra fun y0_in_domain_X => by
  obtain ⟨a0, a1, -⟩ := p_inverse_properties (e := e)
  obtain ⟨a, v, q, n⟩ := bounded_factorial_instance r (y := y.1) fun z => y0_in_domain_X (Subtype.ext z)
  obtain ⟨d', j, m⟩ := bounded_denominator_closed_under_p r a (y := v) ⟨d, 0, by rw [pow_zero, one_mul, ← q]; exact y.2⟩
  obtain ⟨i, w, k⟩ := p_independent_element_in_units r wt (mono r (le_add_self (b := d)) m) (nonunit_iff_valuation_lt_one r ((r.τ.isUnit.pow j).mul (unit_of_not_dvd_O r n)))
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) (d + d' + i).succ_pos
  have t1 : e.v.ν t ^ (d + d' + i + 1) = (p : ℝ)⁻¹ := by rw [← map_pow, ht, e.v.hp.2]
  have l : e.v.ν t < 1 := lt_of_pow_lt_pow_left₀ _ zero_le_one (t1.trans_lt (a1.trans_eq (one_pow _).symm))
  have t0 : t ≠ 0 := fun z => a0.ne (by rw [← t1, z, map_zero, zero_pow (Nat.succ_ne_zero _)])
  have l' : ∀ c ≤ d + d' + i, (p : ℝ)⁻¹ < e.v.ν t ^ c := fun c b =>
    t1 ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos t0) l (Nat.lt_succ_of_le b)
  obtain ⟨ev, E⟩ := exists_evaluation_map r embed_to_r_vector wt ⟨t, (e.valuation_power_set_bound t).2 l.le⟩ l (l' _ le_rfl)
  have le := mono r (show d ≤ d + d' + i by omega)
  have z := h _ (ev.comp (Subring.inclusion le)) ⟨l, l' d (by omega), fun c _ => E.2.2.1 c _, fun _ => E.2.2.2 _⟩
  have h_max_point : r.τ.1 ∈ r.A (d + d' + i) := pow_one r.τ.1 ▸ tau_pow_mem_A r _ 1
  have := congrArg ev (show ⟨_, h_max_point⟩ ^ j * Subring.inclusion le y = p ^ a * (⟨_, h_max_point⟩ ^ i * w.1) from Subtype.ext (by
    change r.τ.1 ^ j * y.1 = p ^ a * (r.τ.1 ^ i * w.1.1)
    rw [← k, q, mul_left_comm]))
  rw [map_mul, show ev (Subring.inclusion le y) = 0 from z, mul_zero, map_mul, map_mul, map_pow, map_pow, map_natCast, E.2.2.2] at this
  exact mul_ne_zero (pow_ne_zero _ (wt.2 p e).2.2.1.1.ne_zero) (mul_ne_zero (pow_ne_zero _ fun z => t0 (congrArg Subtype.val z))
    (w.isUnit.map ev).ne_zero) this.symm
theorem main_structural_result_adic_completeness_and_polynomial_factorization (embed_to_r_vector : power_series_ring_properties) (wt : loc_global_hypotheses) : filtration_pair_condition := fun _ => ⟨2, two_pos, fun p e _ p2 r => ⟨mono r, mem_A_of r, fun _ => mem_A_zero_iff r embed_to_r_vector, fun d j l => by
  have := affine_set r
  haveI := Fact.mk e.v.hp.1
  obtain ⟨k, rfl⟩ : ∃ k, d = j + k := ⟨d - j, by omega⟩
  let u : r.A (j + k) := ⟨_, pi_pow_mem_A r _⟩
  let τ : r.A (j + k) := ⟨r.τ.1, pow_one r.τ.1 ▸ tau_pow_mem_A r _ 1⟩
  have a : u * τ ^ (j + k) = p := Subtype.ext (up r _)
  have p0 : (p : r.A (j + k)) ≠ 0 := fun z => r.local_ring_lift_condition.1.1.ne_zero (congrArg Subtype.val z)
  have : ∀ n : ℕ, ∃ q, (n + 1).factorial • q = (u * τ ^ k) ^ n ∧ u ^ (n - n / 2) ∣ q := fun n => by
    obtain ⟨v, m, c, w⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n + 1).factorial_ne_zero p e.v.hp.1.ne_one
    have b := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := n + 1) n.succ_ne_zero
    have b' := Nat.mul_le_mul (show 2 ≤ p - 1 by omega) ((padicValNat_dvd_iff_le (n + 1).factorial_ne_zero).1 ⟨m, w⟩)
    obtain ⟨s, rfl⟩ : ∃ s, n = v + (v + s) := ⟨n - 2 * v, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = j + k' := ⟨k - j, by omega⟩
    obtain ⟨z, hz⟩ := (adic_complete_unit_from_prime (combined_param r _) e.v.hp.1 ⟨_, a.symm⟩ c).exists_right_inv
    refine ⟨u ^ (v + s) * (z * τ ^ (k' * v + (j + k') * s)), ?_, (pow_dvd_pow u (by omega)).mul_right _⟩
    rw [w, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, ← a]
    linear_combination (u * τ ^ (j + k')) ^ (v + (v + s)) * hz
  choose q q_bracket_bound pm_identity using this
  refine ⟨u, u * τ ^ k, rfl, pi_pow_mul_tau_pow_identity r j k, ⟨.of_ne_zero p0, .of_ne_zero fun z => p0 (by rw [← a, pow_add, mul_left_comm, z, mul_zero]),
    combined_param r _, Ideal.mem_span_singleton.2 ⟨_, a.symm⟩, Ideal.mem_span_singleton.2 ⟨_, rfl⟩, q, q_bracket_bound, fun n => Ideal.mem_span_singleton.2
      ((dvd_pow_self u (by omega)).trans (pm_identity _)), fun s => Filter.eventually_atTop.2 ⟨2 * s, fun n b => ?_⟩⟩, exists_evaluation_map r embed_to_r_vector wt, inst_mem_setOf r embed_to_r_vector wt⟩
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow u (by omega)).trans (pm_identity n)⟩⟩

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.galois_root_adjoin
