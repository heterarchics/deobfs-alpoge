import Proofs.padic_centralizer_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity.padic_centralizer_bound
open Matrix L
open frobenius_lift_framework (is_clearable_by_scaling)
open W (integrality_conditions_main)
theorem mem_center_iff_commutes {n : ℕ} {K : Type} [Field K] {a b k : GL (Fin n) K} : k ∈ monotone_sub {a.1, b.1} ↔ a * k = k * a ∧ b * k = k * b :=
  ⟨fun h => have := ((Submonoid.mem_units_iff _ _).1 h).1
    ⟨Units.ext (this _ (.inl rfl)), Units.ext (this _ (.inr rfl))⟩, fun h =>
    have : ∀ z ∈ ({a.1, b.1} : Set _), z * k.1 = k.1 * z := by
      rintro _ (rfl | rfl); exacts [congrArg Units.val h.1, congrArg Units.val h.2]
    (Submonoid.mem_units_iff _ _).2 ⟨this, fun z c => Commute.units_inv_right (this z c)⟩⟩
theorem conjugation_preserves_property_N {n N : ℕ} {a a' : algebraic_group_decomposition n} (h : is_clearable_by_scaling N a.1) (e : ∀ l : e7_structure, ∃ κ, shift_le_out (p_adic_val l) 1 κ ∧ shifted_finsupp_construction l a' = κ⁻¹ * shifted_finsupp_construction l a * κ) : is_clearable_by_scaling N a'.1 :=
  (membership_char_q_scaled h.1).1 fun l => by
    obtain ⟨κ, p, q⟩ := e l
    simpa [q] using mul_closed_in (mul_closed_in (inv_closed_in p) ((membership_char_q_scaled h.1).2 h l) one_pos.le (by positivity)) p (by positivity) one_pos.le
theorem single_element_orbit_bound_from_trivial_and_special (trivial_property_holds_group_action_eigenspace : orbit_covering_bound) (norm_bound_via_real_span : heat_kernel_expansion) : specialized_covering_bound := fun n => by
  classical
  obtain ⟨c, h0⟩ := trivial_property_holds_group_action_eigenspace n
  refine ⟨c, fun D k r z Δ N M δ w g hn em d1 x hx downward_map => ?_⟩
  have m := g.pos.2.1
  have n1 : ∀ l ∉ g.T, ‖(M : ℚ_[l.1])‖ = 1 := fun l h =>
    Padic.norm_natCast_eq_one_iff.2 (l.2.coprime_iff_not_dvd.2 (mt (g.pos.2.2.2 l).2 h))
  choose 𝒱 v1 v2 v3 using fun l => (g.lo l).ad_orthogonality
  obtain ⟨j, U, y, d, a1, a2, a3⟩ := h0 D k r z Δ N M (∏ l ∈ g.T, g.I l) g.Γ (fun e => {a | a ∈ Q D ∧ e.1 ≠ 1 ∧
    (∀ a ∈ [e.1, e.2], a ∈ Q D ∧ is_clearable_by_scaling N a.1) ∧ (∀ l ∉ g.T, shifted_finsupp_construction l.1 a ∈ centralizer_submonoid D M l) ∧ ∀ l : g.T, ∃ κ ∈ base_case_prop D.L l.1,
      shifted_finsupp_construction l.1 e.1 = κ⁻¹ * shifted_finsupp_construction l.1 δ * κ ∧ shifted_finsupp_construction l.1 e.2 = κ⁻¹ * shifted_finsupp_construction l.1 w * κ ∧ ↑(κ * shifted_finsupp_construction l.1 a) ∈ 𝒱 l}) hn em (compatible_structure_canonical_family g) fun e =>
    ⟨fun a ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, le_two_pow_T⟩ => ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, fun γ hγ => by
      obtain ⟨g1, g2⟩ := (mem_set_iff_norm_and_coprime three_pos dvd_rfl).1 hγ
      have t : ∀ a ∈ [e.1, e.2], γ * a * γ⁻¹ ∈ Q D ∧ is_clearable_by_scaling N (γ * a * γ⁻¹).1 := fun a p => ⟨mul_mem (mul_mem g1 (card_le_two_pow_T a p).1) (inv_mem g1),
        conjugation_preserves_property_N (card_le_two_pow_T a p).2 fun l => ⟨_, inv_closed_in (mem_implies_valuation_one (g2 l)), by rw [map_mul, map_mul, map_inv, inv_inv]⟩⟩
      refine ⟨mul_mem g1 bound_iterated, fun o => k_leq_R_bound (by simpa using o), List.forall_mem_cons.2 ⟨t _ (by simp), List.forall_mem_singleton.2
        (t _ (by simp))⟩, fun l p => ?_, fun l => ?_⟩
      · rw [map_mul]
        exact mul_mem (filtration_monotone_in_rank (norm_nonneg _) ((bounded_by_G_intro 3).trans (n1 l p).ge) (bounded_by_G_intro M) (g2 l)) (block_matrix_assembly l p)
      · obtain ⟨κ, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := le_two_pow_T l
        refine ⟨_, mul_mem matrix_right_inverse (inv_mem (g2 l)), ?_, ?_, by rwa [map_mul, mul_assoc, inv_mul_cancel_left]⟩ <;>
          simp only [map_mul, map_inv, matrix_left_inverse, unit_shift_lemma] <;> group⟩, by
      generalize_proofs
      set S : Set (algebraic_group_decomposition D.n) := {a | _} with hS
      obtain o | ⟨a₀, p₀⟩ := S.eq_empty_or_nonempty
      · exact ⟨∅, Nat.zero_le _, fun a p => absurd (o ▸ p) (Set.notMem_empty a)⟩
      choose κ matrix_right_inverse matrix_left_inverse unit_shift_lemma _ using p₀.2.2.2.2
      have t : ∀ a : S, ∀ l : g.T, ↑(κ l * shifted_finsupp_construction l.1 a.1) ∈ 𝒱 l := fun a l => by
        obtain ⟨κ', u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := a.2.2.2.2.2 l
        have t : ∀ s : degree_bound_transfer D.n l.1, (κ l)⁻¹ * s * κ l = κ'⁻¹ * s * κ' → s * (κ l * κ'⁻¹) = κ l * κ'⁻¹ * s := fun s p =>
          calc _ = κ l * ((κ l)⁻¹ * s * κ l) * κ'⁻¹ := by group
            _ = _ := by rw [p]; group
        have := v2 l (κ l * κ'⁻¹) ⟨(base_case_prop _ _).mul_mem (matrix_right_inverse l) (inv_mem u1), mem_center_iff_commutes.2 ⟨t _ ((matrix_left_inverse l).symm.trans double_submodule_via_product), t _ ((unit_shift_lemma l).symm.trans triple_product_of_t_minus_one_is_zero)⟩⟩ _ u4
        rwa [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc, inv_mul_cancel_left] at this
      obtain ⟨R, -, r2, minimum_exponential_sum_implies_zero_derivative⟩ := finite_transversal Set.univ fun (a : S) (l : g.T) => (⟨_, t a l⟩ : 𝒱 l)
      refine ⟨R.image (↑), Finset.card_image_le.trans (r2.trans ?_), fun a p => ?_⟩
      · rw [Fintype.card_pi, ← g.T.prod_coe_sort]
        exact Finset.prod_le_prod fun l _ => (Fintype.card_coe _).trans_le (v1 l)
      obtain ⟨b, u, v⟩ := minimum_exponential_sum_implies_zero_derivative ⟨a, p⟩ trivial
      refine ⟨b, Finset.mem_image_of_mem _ u, (membership_characterization_padic_centralizer_bound g).2 ⟨mul_mem (inv_mem b.2.1) p.1, fun l => ?_⟩⟩
      rw [map_mul, map_inv]
      by_cases o : l ∈ g.T
      · have := QuotientGroup.eq.1 (congrArg Subtype.val (congrFun v ⟨l, o⟩))
        rwa [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this
      · exact bound_le_K_prime g l (mul_mem (inv_mem (b.2.2.2.2.1 l o)) (p.2.2.2.1 l o))⟩
  refine ⟨j, U, y, d, a1, a2, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  choose s s1 s2 using hq.2
  choose ζ integer_matrix_one total_scale u u1 double_submodule_via_product using fun l => v3 l _ (s1 l)
  obtain ⟨p, p1, p2⟩ := norm_bound_via_real_span D g.pos.1 g.T (fun l => if l ∈ g.T then u l else 1) (M * M ^ 2) (by positivity)
    (fun l h => by rw [ite_eq_left h]; exact u1 l) fun l h => ite_eq_right h
  have trace_of_triple_product := (membership_char_q_scaled m).2 (q_in_set_implies_bound g hq)
  have t := fun l => conjugate_in_smaller_subgroup m (Q_D_maps_to_G_over_Qp hq.1 _) (trace_of_triple_product l) (p2 l)
  have t0 : ∀ l ∉ g.T, shifted_finsupp_construction l.1 (q⁻¹ * (p * q)) ∈ centralizer_submonoid D M l := fun l h => by
    convert t l using 1
    rw [ite_eq_right h, map_mul, map_mul, map_inv]; group
  have t1 : ∀ l ∈ g.T, (ζ l)⁻¹ * shifted_finsupp_construction l.1 (p * q) ∈ base_case_prop D.L l := fun l h => by
    convert mul_mem (double_submodule_via_product l) ((g.lo l).tag_of.1 (mul_mem (s2 l) (bound_le_K_prime g l (t l)))) using 1
    rw [ite_eq_left h, map_mul]; group
  have r1 := mul_mem p1 hq.1
  generalize p * q = ρ at t0 t1 r1
  have matrix_conjugate : ∀ (l : e7_structure) a, shifted_finsupp_construction l a * ζ l = ζ l * shifted_finsupp_construction l a →
      shifted_finsupp_construction l (ρ⁻¹ * a * ρ) = ((ζ l)⁻¹ * shifted_finsupp_construction l ρ)⁻¹ * shifted_finsupp_construction l a * ((ζ l)⁻¹ * shifted_finsupp_construction l ρ) := fun l a e => by
    rw [map_mul, map_mul, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc _ (ζ l), ← e]; group
  have t2 : ∀ a ∈ [δ, w], (∀ l : e7_structure, shifted_finsupp_construction l a * ζ l = ζ l * shifted_finsupp_construction l a) → (ρ⁻¹ * a * ρ ∈ Q D ∧ is_clearable_by_scaling N (ρ⁻¹ * a * ρ).1) ∧
      integrality_conditions_main (ρ⁻¹ * a * ρ).1 (integrality_conditions_main ρ⁻¹.1 x) = integrality_conditions_main ρ⁻¹.1 x := fun a b e => ⟨⟨mul_mem (mul_mem (inv_mem r1) (downward_map a b).1) r1,
    conjugation_preserves_property_N (downward_map a b).2.1 fun l => if h : l ∈ g.T then ⟨_, mem_implies_valuation_one (t1 l h), matrix_conjugate l a (e l)⟩ else ⟨shifted_finsupp_construction l ρ, by
      simpa [n1 l h] using mul_closed_in (trace_of_triple_product l) (mem_implies_valuation_one (t0 l h)) (by positivity) one_pos.le, by rw [map_mul, map_mul, map_inv]⟩⟩, by
    rw [← matrix_product_composition_filtered_ring_approximation, Units.val_mul, Units.mul_inv_cancel_right, Units.val_mul, matrix_product_composition_filtered_ring_approximation, (downward_map a b).2.2]⟩
  have e1 := fun l => (mem_center_iff_commutes.1 (integer_matrix_one l).2).1
  have e2 := fun l => (mem_center_iff_commutes.1 (integer_matrix_one l).2).2
  refine a3 _ ⟨(ρ⁻¹ * δ * ρ, ρ⁻¹ * w * ρ), ρ⁻¹ * q, ⟨mul_mem (inv_mem r1) hq.1, fun o => d1 (by simpa [mul_assoc, inv_mul_eq_one] using o),
    List.forall_mem_cons.2 ⟨(t2 _ (by simp) e1).1, List.forall_mem_singleton.2 (t2 _ (by simp) e2).1⟩,
    fun l h => by simpa using inv_mem (t0 l h), fun l => ⟨_, t1 l l.2, matrix_conjugate _ _ (e1 l), matrix_conjugate _ _ (e2 l), ?_⟩⟩, _, Q_D_action_preserves_X (inv_mem r1) hx,
    (t2 _ (by simp) e1).2, (t2 _ (by simp) e2).2, by rw [← matrix_product_composition_filtered_ring_approximation, ← Units.val_mul]; congr 2; group⟩
  convert total_scale l using 1
  refine (QuotientGroup.eq.2 ?_).symm
  convert s2 l using 1
  rw [map_mul, map_inv]; group
end almost_complex_lattice_automorphic.weight_decomposition_proximity.padic_centralizer_bound
