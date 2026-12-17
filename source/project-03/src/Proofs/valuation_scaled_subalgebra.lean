import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace meromorphic_germ_field

variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

def implies_loc (R : Subalgebra O K) (W : ValuationSubring K) : Subalgebra O K where
  carrier := {f | ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R}
  mul_mem' := by
    rintro f g ⟨s, hs, hs1, approximation_bound_transfer⟩ ⟨t, ht, height_eq_one_when_in_ring, divisibility_property_for_object⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, height_eq_one_when_in_ring, one_mul], ?_⟩
    have e : s * t * (f * g) = (s * f) * (t * g) := by ring
    rw [e]; exact R.mul_mem approximation_bound_transfer divisibility_property_for_object
  add_mem' := by
    rintro f g ⟨s, hs, hs1, approximation_bound_transfer⟩ ⟨t, ht, height_eq_one_when_in_ring, divisibility_property_for_object⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, height_eq_one_when_in_ring, one_mul], ?_⟩
    have e : s * t * (f + g) = t * (s * f) + s * (t * g) := by ring
    rw [e]; exact R.add_mem (R.mul_mem ht approximation_bound_transfer) (R.mul_mem hs divisibility_property_for_object)
  algebraMap_mem' a := ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact R.algebraMap_mem a⟩

theorem valuation_scaled_subalgebra_mem_iff {R : Subalgebra O K} {W : ValuationSubring K} {f : K} :
    f ∈ implies_loc R W ↔ ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R := Iff.rfl

theorem valuation_eq_one_implies_nonzero {W : ValuationSubring K} {s : K} (h : W.valuation s = 1) : s ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact zero_ne_one h

theorem subalgebra_le_valuation_scaled (R : Subalgebra O K) (W : ValuationSubring K) : R ≤ implies_loc R W :=
  fun f hf => ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact hf⟩

theorem inverse_in_ring {R : Subalgebra O K} {W : ValuationSubring K} {s : K} (hs : s ∈ R)
    (h : W.valuation s = 1) : s⁻¹ ∈ implies_loc R W :=
  ⟨s, hs, h, by rw [mul_inv_cancel₀ (valuation_eq_one_implies_nonzero h)]; exact R.one_mem⟩

theorem multiplicative_coord_bound {R : Subalgebra O K} {W : ValuationSubring K} (hR : (R : Set K) ⊆ W) {f : K}
    (hf : f ∈ implies_loc R W) : f ∈ W := by
  obtain ⟨s, hs, hs1, approximation_bound_transfer⟩ := hf
  have h := (W.valuation_le_one_iff _).2 (hR approximation_bound_transfer)
  rw [map_mul, hs1, one_mul] at h
  exact (W.valuation_le_one_iff _).1 h

end meromorphic_germ_field

theorem meromorphic_germ_field : prop_germ_structure_exists := by
  intro h_second_intro h_transfer hComp term_vkusjh h_intro_93 h_apply_6 M Γ Q hQ
  obtain ⟨-, W, hWV, hW⟩ := hComp M.K Γ.L Γ.V Γ.ρ Q Γ.surjective_cover
  have h_intro_var_20 : Over M.O W := fun a => ((hW ⟨_, Γ.base a⟩).1).2 (by rw [Γ.const]; exact hQ _)
  obtain ⟨c, hc, s_comp_c_eq⟩ := M.atlas.cover W h_intro_var_20
  have c_in_span : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hWV (s_comp_c_eq hx)
  obtain ⟨⟨B, hB, h_is_affine_open⟩, u, hu, hu1, step_result⟩ := h_apply_6 M Γ c hc c_in_span
  set A := meromorphic_germ_field.implies_loc c.1 W with hA
  have h_w_bound_4 : ∀ {f}, f ∈ A → f ∈ W := fun hf => meromorphic_germ_field.multiplicative_coord_bound s_comp_c_eq hf
  have hermitian_matrix_eq : c.1 ≤ A := meromorphic_germ_field.subalgebra_le_valuation_scaled c.1 W
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hinj : Function.Injective (algebraMap M.O M.K) := by
    rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
    exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)
  have step : ∀ f ∈ Γ.V, ϖ • f ∈ A → f ∈ A := by
    rintro f h_f_property ⟨s, hs, hs1, approximation_bound_transfer⟩
    have hρ : Γ.ρ ⟨_, c_in_span approximation_bound_transfer⟩ = 0 := by
      have e : (⟨_, c_in_span approximation_bound_transfer⟩ : Γ.V) = ⟨s, c_in_span hs⟩ * ⟨_, Γ.base ϖ⟩ * ⟨f, h_f_property⟩ := by
        apply Subtype.ext
        show s * (ϖ • f) = s * algebraMap M.O M.K ϖ * f
        rw [Algebra.smul_def]; ring
      have hr : IsLocalRing.residue M.O ϖ = 0 :=
        (IsLocalRing.residue_eq_zero_iff ϖ).2 (hmax ▸ Ideal.mem_span_singleton_self ϖ)
      rw [e, map_mul, map_mul, Γ.const, hr, map_zero, mul_zero, zero_mul]
    obtain ⟨a', ha', b', hb', he⟩ := step_result ⟨_, c_in_span approximation_bound_transfer⟩ approximation_bound_transfer hρ
    rw [hmax] at ha'
    obtain ⟨a'', rfl⟩ := Ideal.mem_span_singleton'.1 ha'
    refine ⟨u.1 * s, c.1.mul_mem hu hs, ?_, ?_⟩
    · rw [map_mul, hs1, mul_one]; exact (hW u).2.2 (by rw [hu1, map_one])
    · have h_varpi_ne_zero : algebraMap M.O M.K ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
      have e : u.1 * s * f = a'' • b' := by
        apply mul_left_cancel₀ h_varpi_ne_zero
        have coroot_commutes_with_other_e : u.1 * (s * (ϖ • f)) = (a'' * ϖ) • b' := he
        simp only [Algebra.smul_def, map_mul] at coroot_commutes_with_other_e ⊢
        linear_combination coroot_commutes_with_other_e
      rw [e]; exact c.1.smul_mem hb' a''
  have pow : ∀ n : ℕ, ∀ f ∈ Γ.V, ϖ ^ n • f ∈ A → f ∈ A := by
    intro n
    induction n with
    | zero => intro f _ h; simpa using h
    | succ n ih =>
      intro f h_f_property h
      refine step f h_f_property (ih _ ?_ (by rw [smul_smul, ← pow_succ]; exact h))
      rw [Algebra.smul_def]; exact Γ.V.mul_mem _ _ (Γ.base ϖ) h_f_property
  refine ⟨A, ⟨hQ, fun f hf => hWV (h_w_bound_4 hf), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    ext q
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hW f).1.1 (h_w_bound_4 hf)
    · intro hq
      have h_common_denom_2 : ((B.toSubring : Subring Γ.L) : Set Γ.L) ⊆ Q := by
        intro x hx
        have hx' : x ∈ (B : Set Γ.L) := hx
        rw [hB] at hx'
        obtain ⟨g, hg, rfl⟩ := hx'
        exact (hW g).1.1 (s_comp_c_eq hg)
      obtain ⟨-, -, hloc⟩ := h_second_intro Γ.L B.toSubring h_is_affine_open.is_dedekind_domain h_is_affine_open.fraction
      obtain ⟨s', hs', h_integral_elem, h_local_result⟩ := (hloc Q h_common_denom_2).1 q hq
      have hs'' : s' ∈ (B : Set Γ.L) := hs'
      have hsq : s' * q ∈ (B : Set Γ.L) := h_local_result
      rw [hB] at hs'' hsq
      obtain ⟨s, hs, rfl⟩ := hs''
      obtain ⟨b, hb, hbq⟩ := hsq
      have hs1 : W.valuation s.1 = 1 := (hW s).2.2 h_integral_elem
      have hs0 : s.1 ≠ 0 := meromorphic_germ_field.valuation_eq_one_implies_nonzero hs1
      have hfA : b.1 * s.1⁻¹ ∈ A :=
        ⟨s.1, hs, hs1, by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]; exact hb⟩
      refine ⟨⟨_, hWV (h_w_bound_4 hfA)⟩, hfA, ?_⟩
      have place_pos : Γ.ρ s ≠ 0 := fun h => by rw [h, map_zero] at h_integral_elem; exact zero_ne_one h_integral_elem
      apply mul_left_cancel₀ place_pos
      rw [← hbq, ← map_mul]
      congr 1
      apply Subtype.ext
      show s.1 * (b.1 * s.1⁻¹) = b.1
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  ·
    intro f hf hf1
    have h_sign_zmod2_2 : W.valuation f.1 = 1 := (hW f).2.2 hf1
    obtain ⟨s, hs, hs1, approximation_bound_transfer⟩ := hf
    refine ⟨s * f.1, approximation_bound_transfer, by rw [map_mul, hs1, h_sign_zmod2_2, one_mul], ?_⟩
    rw [mul_assoc, mul_inv_cancel₀ (meromorphic_germ_field.valuation_eq_one_implies_nonzero h_sign_zmod2_2), mul_one]; exact hs
  ·
    have hnR : IsNoetherianRing c.1 := (h_transfer M.O M.K c.1 c.2 (M.atlas.adjoin_subalgebra c hc)).1
    let S : Submonoid c.1 :=
      { carrier := {s | W.valuation (s : M.K) = 1}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          show W.valuation ((a : M.K) * b) = 1
          rw [map_mul, ha, hb, one_mul] }
    let _ : Algebra c.1 A := (Subalgebra.inclusion hermitian_matrix_eq).toRingHom.toAlgebra
    have : IsLocalization S A :=
      { map_units := fun y => by
          refine isUnit_iff_exists_inv.2 ⟨⟨_, meromorphic_germ_field.inverse_in_ring y.1.2 y.2⟩, ?_⟩
          apply Subtype.ext
          show (y.1 : M.K) * (y.1 : M.K)⁻¹ = 1
          exact mul_inv_cancel₀ (meromorphic_germ_field.valuation_eq_one_implies_nonzero y.2)
        surj := fun z => by
          obtain ⟨s, hs, hs1, log_height_upper_bound_height_bounds_and_monotonicity⟩ := z.2
          refine ⟨(⟨_, log_height_upper_bound_height_bounds_and_monotonicity⟩, ⟨⟨s, hs⟩, hs1⟩), ?_⟩
          apply Subtype.ext
          show (z : M.K) * s = s * z
          ring
        exists_of_eq := fun {x y} h => ⟨1, by
          have e' := congrArg (fun a : A => (a : M.K)) h
          have e : (x : M.K) = y := e'
          rw [Subtype.ext e]⟩ }
    exact IsLocalization.isNoetherianRing S A hnR
  ·
    intro f h_f_property a ha haf
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    refine pow n f h_f_property ?_
    have h := A.smul_mem haf (↑v⁻¹ : M.O)
    rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h
  ·
    intro f hf
    obtain ⟨h_periodic_affine, -, hmem⟩ := term_vkusjh M c hc
    let C : Subring M.K :=
      { carrier := {g | ∃ a : M.O, a ≠ 0 ∧ a • g ∈ A}
        zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact A.zero_mem⟩
        one_mem' := ⟨1, one_ne_zero, by rw [one_smul]; exact A.one_mem⟩
        add_mem' := by
          rintro g h ⟨a, ha, h_sum_le_tower⟩ ⟨b, hb, b_is_homogeneous⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g + h) = b • (a • g) + a • (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.add_mem (A.smul_mem h_sum_le_tower b) (A.smul_mem b_is_homogeneous a)
        mul_mem' := by
          rintro g h ⟨a, ha, h_sum_le_tower⟩ ⟨b, hb, b_is_homogeneous⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g * h) = (a • g) * (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.mul_mem h_sum_le_tower b_is_homogeneous
        neg_mem' := by
          rintro g ⟨a, ha, h_sum_le_tower⟩
          exact ⟨a, ha, by rw [smul_neg]; exact A.neg_mem h_sum_le_tower⟩ }
    have hle : (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring ≤ C := by
      intro g hg
      obtain ⟨a, ha, h_sum_le_tower⟩ := (hmem g).1 hg
      exact ⟨a, ha, hermitian_matrix_eq h_sum_le_tower⟩
    obtain ⟨prime_spec_base_iff, -, -⟩ :=
      h_second_intro M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring h_periodic_affine.is_dedekind_domain h_periodic_affine.fraction
    have hfC : f ∈ C := by
      refine prime_spec_base_iff C hle f (fun W' hW' => hf W' (fun x => hW' ?_) (fun g hg => hW' ?_))
      · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors M.O) x
        refine ⟨q, nonZeroDivisors.ne_zero q.2, ?_⟩
        have e : (q : M.O) • algebraMap M.F M.K x = algebraMap M.O M.K p := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K,
            IsScalarTower.algebraMap_apply M.O M.F M.K p, ← map_mul, mul_comm]
          exact congrArg _ hpq
        rw [e]; exact A.algebraMap_mem p
      · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hg⟩
    exact hfC
  ·
    refine ⟨c, hc, hermitian_matrix_eq, fun f hf => ?_⟩
    obtain ⟨s, hs, hs1, approximation_bound_transfer⟩ := hf
    exact ⟨s, hs, meromorphic_germ_field.valuation_eq_one_implies_nonzero hs1, meromorphic_germ_field.inverse_in_ring hs hs1, approximation_bound_transfer⟩

end bounded_height_framework.smooth_proper_integral_curve
