import Proofs.norm_preserving_automorphisms
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace almost_complex_lattice_automorphic.number_theoretic_transfer.local_ring_discriminant
open IntermediateField IsUltrametricDist
noncomputable section
variable {C : Type} [NormedField C] [IsUltrametricDist C] {K : Subfield C} {p : ℕ} [hp : Fact p.Prime] [IsAlgClosed C] [CharZero C]

open Classical in
theorem ext_galois_basis (lt : ‖(p : C)‖ < 1) (hK : ∀ a ∈ K, (‖a‖ < 1 → ‖a‖ ≤ ‖(p : C)‖) ∧ (‖a‖ ≤ 1 → ∃ c ∈ K, ‖a - c ^ p‖ < 1))
    (iso : ∀ σ : C ≃+* C, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ‖σ a‖ = ‖a‖) {N : Subgroup (height_growth_structure K)} (h : N ∈ growth_bound_structure K) :
    ∃ (n : ℕ) (x y : Fin n → C) (α : C), (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) →
      w ∈ algebraicClosure K C ∧ (∀ g ∈ N ⊓ (prod_pow_units K p).ker, g.1 w = w) ∧ ‖w‖ ≤ p) ∧
      (∀ h ∈ (prod_pow_units K p).ker, ∑ i, x i * h.1 (y i) = if h ∈ N then 1 else 0) ∧
      ∑ᶠ c : (prod_pow_units K p).ker ⧸ N.subgroupOf (prod_pow_units K p).ker, c.out.1.1 α = 1 := by
  obtain ⟨n1, shift_two, -⟩ := normal_finite_index_closed_under_meet h
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := h
  have ker := kernel_characterization_trivial_action (K := K) (p := p)
  have trace_norm_lt_one_implies_x_small : (prod_pow_units K p).ker.Normal := inferInstance
  generalize (prod_pow_units K p).ker = H at *
  letI := Fintype.ofFinite (H ⧸ N.subgroupOf H)
  obtain ⟨d, hd⟩ : ∃ d, Fintype.card (H ⧸ N.subgroupOf H) = d + 1 := Nat.exists_eq_add_one_of_ne_zero Fintype.card_ne_zero
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.1.one_lt
  obtain ⟨r, height_zero_real, r1, r2⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (p : ℝ)⁻¹ ≤ r ^ d := by
    have a := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ p1) (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ)⁻¹)
    exact ⟨_, by positivity, a, (Real.rpow_inv_natCast_pow (by positivity) d.succ_ne_zero).symm.trans_le
      (pow_le_pow_of_le_one (by positivity) a.le d.le_succ)⟩
  obtain ⟨y, y0_in_domain_X, one_le_y_x, y2⟩ := tau_difference_formula (NormedField.toAbsoluteValue C) K b r hp.1 norm_add_le_max lt hK iso bound_iterated r1
  obtain ⟨F, hF⟩ : ∃ F : Subfield C, ∀ w, w ∈ F ↔ w ∈ algebraicClosure K C ∧ ∀ g ∈ N ⊓ H, g.1 w = w :=
    ⟨(algebraicClosure K C).toSubfield ⊓ ⨅ g ∈ N ⊓ H, RingHom.eqLocusField (g.1 : C →+* C) (RingHom.id C), fun w => by
      simp only [Subfield.mem_inf, Subfield.mem_iInf]; rfl⟩
  have construct_M_F : y ∈ F := Subfield.closure_le.2 (by
    rintro a ((e | e) | ⟨j, e⟩)
    exacts [(hF a).2 ⟨IntermediateField.algebraMap_mem _ (⟨a, e⟩ : K), fun g _ => g.2.2 a e⟩,
      (hF a).2 ⟨mem_algebraicClosure_iff.2 (bound_iterated a e), fun g hg => (card_le_two_pow_T g).1 hg.1 a e⟩,
      (hF a).2 ⟨mem_algebraicClosure_iff.2 (root_of_unity_is_algebraic e), fun g hg => (ker g).1 hg.2 a j e⟩]) y0_in_domain_X
  obtain ⟨Y, hY⟩ : ∃ Y : H ⧸ N.subgroupOf H → C, ∀ h : H, Y h = h.1.1 y := ⟨fun c => c.out.1.1 y, fun h => by
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (N.subgroupOf H) h
    beta_reduce
    rw [e]
    exact congrArg h.1.1 (((hF y).1 construct_M_F).2 n.1.1 ⟨n.2, n.1.2⟩)⟩
  have eigenvalue_condition_pullback : Y 1 = y := hY 1
  have act : ∀ (h : H) c, h.1.1 (Y c) = Y (h * c) := fun h c => QuotientGroup.induction_on c fun g => by
    rw [← QuotientGroup.mk_mul, hY, hY]; rfl
  have anticommutator_linear_combination_minus : ∀ c c' : H ⧸ N.subgroupOf H, c.out.1.1 (Y c') = Y (c * c') := fun c c' => by rw [act, QuotientGroup.out_eq']
  have sep : ∀ c, c ≠ 1 → r < ‖y - Y c‖ := fun c => QuotientGroup.induction_on c fun g c => by
    rw [hY, norm_sub_rev]
    refine y2 g.1.1 g.1.2.2 ((ker _).1 g.2) (by_contra fun e => c ((QuotientGroup.eq_one_iff g).2 ((card_le_two_pow_T _).2 fun a ha => ?_)))
    exact by_contra fun n => e ⟨a, ha, n⟩
  have inj : Function.Injective Y := fun c c' e => inv_mul_eq_one.1 (by_contra fun n => (sep _ n).not_ge (by
    rw [← anticommutator_linear_combination_minus, ← e, anticommutator_linear_combination_minus, inv_mul_cancel, eigenvalue_condition_pullback, sub_self, norm_zero]; exact height_zero_real))
  let T := F.toSubring ⊓ main_hypotheses_bundle_automorphic_transfer_framework_2 C
  have YT : ∀ c, Y c ∈ T := fun c => QuotientGroup.induction_on c fun g => by
    rw [hY]
    exact ⟨(hF _).2 ⟨mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 ((hF y).1 construct_M_F).1).algHom (height_growth_structure.integrality_transfer_through_injective_map g.1).toAlgHom),
      fun n hn => g.1.1.symm_apply_eq.1 (((hF y).1 construct_M_F).2 (g.1⁻¹ * n * g.1) ⟨n1.conj_mem' _ hn.1 _, trace_norm_lt_one_implies_x_small.conj_mem' _ hn.2 _⟩)⟩,
      (g.1.2.1 y).trans_le one_le_y_x⟩
  have cd : (Finset.univ.erase (1 : H ⧸ N.subgroupOf H)).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hd]; rfl
  obtain ⟨D, hD⟩ : ∃ D, D = ∏ c ∈ Finset.univ.erase 1, (y - Y c) := ⟨_, rfl⟩
  have D1 : (p : ℝ)⁻¹ ≤ ‖D‖ := r2.trans (by
    rw [hD, norm_prod, ← cd, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => height_zero_real) fun c hc => (sep c (Finset.ne_of_mem_erase hc)).le)
  have zero_pos_def : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) D1
  have dvd_map : ∀ w ∈ T, w / D ∈ F ∧ ‖w / D‖ ≤ p := fun w hw => ⟨div_mem hw.1 (hD ▸ prod_mem fun c _ => sub_mem construct_M_F (YT c).1), by
    rw [norm_div, div_le_iff₀ zero_pos_def]
    exact le_trans hw.2 ((inv_le_iff_one_le_mul₀' (by positivity)).1 D1)⟩
  have imag_part : y ∈ T := ⟨construct_M_F, one_le_y_x⟩
  refine ⟨d + 1, fun i => (Lagrange.nodal (Finset.univ.erase 1) Y).coeff i / D, fun i => y ^ i.1, y ^ d / D, fun w hw => ?_,
    fun h hh => ?_, ?_⟩
  · rw [← and_assoc, ← hF]
    obtain rfl | ⟨i, rfl | rfl⟩ := hw
    · exact dvd_map _ (pow_mem imag_part d)
    · refine dvd_map _ ?_
      rw [show Lagrange.nodal (Finset.univ.erase 1) Y = (Lagrange.nodal (Finset.univ.erase 1) fun c => (⟨Y c, YT c⟩ : T)).map
        T.subtype by simp [Lagrange.nodal, Polynomial.map_prod], Polynomial.coeff_map]
      exact Subtype.property _
    · exact ⟨pow_mem construct_M_F _, (two_pow_q_leq_C one_le_y_x _).trans p1.le⟩
  · simp only [map_pow, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range fun i => (Lagrange.nodal (Finset.univ.erase 1) Y).coeff i * h.1 y ^ i,
      ← Polynomial.eval_eq_sum_range' (by rw [Lagrange.natDegree_nodal, cd]; exact d.lt_succ_self)]
    split_ifs with c
    · rw [((hF y).1 construct_M_F).2 h ⟨c, hh⟩, Lagrange.eval_nodal, ← hD, div_self (norm_pos_iff.1 zero_pos_def)]
    · rw [← hY ⟨h, hh⟩, Lagrange.eval_nodal_at_node (Finset.mem_erase.2 ⟨mt (QuotientGroup.eq_one_iff (N := N.subgroupOf H) ⟨h, hh⟩).1 c,
        Finset.mem_univ _⟩), zero_div]
  · have := Lagrange.coeff_eq_sum (s := Finset.univ) inj.injOn (P := Polynomial.X ^ d) (by
      rw [Polynomial.degree_X_pow, Finset.card_univ, hd]; exact_mod_cast d.lt_succ_self)
    rw [Finset.card_univ, hd, Nat.add_sub_cancel, Polynomial.coeff_X_pow_self] at this
    rw [finsum_eq_sum_of_fintype, this]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hD, ← eigenvalue_condition_pullback, map_div₀, map_pow, map_prod, anticommutator_linear_combination_minus, mul_one, Polynomial.eval_pow, Polynomial.eval_X]
    exact congrArg _ (Finset.prod_equiv (Equiv.mulLeft c) (fun i => by simp) fun i _ => by rw [map_sub, anticommutator_linear_combination_minus, anticommutator_linear_combination_minus, mul_one]; rfl)

end
end almost_complex_lattice_automorphic.number_theoretic_transfer.local_ring_discriminant
