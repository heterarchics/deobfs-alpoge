import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace opaque_main_result_2

variable {K : Type} [Field K]

theorem valuation_lt_one_of_le {W P : ValuationSubring K} (h : W ≤ P) {x : K} (hx : P.valuation x < 1) :
    W.valuation x < 1 :=
  (ValuationSubring.mem_nonunits_iff (A := W)).1
    ((ValuationSubring.nonunits_le_nonunits.2 h)
      ((ValuationSubring.mem_nonunits_iff (A := P)).2 hx))

theorem valuation_unit_has_val_one {P : ValuationSubring K} {x : K} (h0 : x ≠ 0) (h1 : x ∈ P) (h2 : x⁻¹ ∈ P) :
    P.valuation x = 1 := by
  have a := (P.valuation_le_one_iff x).2 h1
  have b := (P.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at b
  have hpos : 0 < P.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0)
  exact le_antisymm a ((inv_le_one₀ hpos).1 b)

theorem valuation_mul_lt_one_valuation_subring_order_properties {P : ValuationSubring K} {a x : K} (ha : a ∈ P) (hx : P.valuation x < 1) :
    P.valuation (a * x) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff a).2 ha)) hx

end opaque_main_result_2

theorem opaque_main_result_2 : extended_structure_implies_valuation_subring_approximation := by
  intro hb hcg divisibility_property_for_object M Γ P₀ T B hB P hP W h_intro_param hW
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax : IsLocalRing.maximalIdeal M.O = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  have h_pi_in_subring : π ∈ IsLocalRing.maximalIdeal M.O := by rw [hmax]; exact Ideal.mem_span_singleton_self π
  have abs_fp_eq_fp : Over M.F P := (hB.place P (Set.mem_insert_of_mem _ hP)).1
  have hinj : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ≠ 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)
  have h_integral_unit_inv : ∀ a : M.O, a ≠ 0 → algebraMap M.O M.K a ∈ P ∧ (algebraMap M.O M.K a)⁻¹ ∈ P := by
    intro a _
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]
    exact ⟨abs_fp_eq_fp _, abs_fp_eq_fp _⟩
  have h_val_eq_one_6 : ∀ a : M.O, a ≠ 0 → P.valuation (algebraMap M.O M.K a) = 1 := fun a ha =>
    opaque_main_result_2.valuation_unit_has_val_one (hinj a ha) (h_integral_unit_inv a ha).1 (h_integral_unit_inv a ha).2
  set p : M.K := algebraMap M.O M.K π with hp
  have pi_ne_zero_2 : π ≠ 0 := hπ.ne_zero
  have hp0 : p ≠ 0 := hinj π pi_ne_zero_2
  have hpP : p ∈ P := (h_integral_unit_inv π pi_ne_zero_2).1
  have h_inv_in_ring_2 : p⁻¹ ∈ P := (h_integral_unit_inv π pi_ne_zero_2).2
  have hpW : W.valuation p < 1 := hW.2 π h_pi_in_subring
  have gauss_valuation_on_polynomials : ∀ c ∈ IsLocalRing.maximalIdeal M.O, ∃ c' : M.O, c = π * c' := by
    intro c hc
    rw [hmax, Ideal.mem_span_singleton'] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, by rw [← ha, mul_comm]⟩
  have h_meromorphic_entries : ∀ x, P.valuation x < 1 → x ∈ W := fun x hx =>
    (W.valuation_le_one_iff x).1 (opaque_main_result_2.valuation_lt_one_of_le h_intro_param hx).le
  have germ : ∀ Q A, good_chart_condition Γ Q A → valuation_dominance_condition_main_multivariable_approximation W (A : Set M.K) →
      (∀ P' ∈ insert P₀ T, (A : Set M.K) ⊆ P' → P' = P) ∧
      (∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1) ∧
      ∀ y ∈ W, ∃ a ∈ A, P.valuation (y - a) < 1 := by
    intro Q A hA hdom
    have h_w_bound_2 : ∀ x ∈ A, x ∈ W := fun x hx => hdom.1 hx
    have h_sigma_3 : (A : Set M.K) ⊆ P := fun x hx => h_intro_param (hdom.1 hx)
    obtain ⟨huniq, h_main_bound_4⟩ := divisibility_property_for_object M Γ Q A (insert P₀ T) hA hB.chain_from_atTop_convergence hB.place P
      (Set.mem_insert_of_mem _ hP) h_sigma_3
    have prime_le_pb : ∀ f : Γ.V, f.1 ∈ A → Q.valuation (Γ.ρ f) ≤ 1 := by
      intro f hf
      have : Γ.ρ f ∈ (Q : Set Γ.L) := hA.image ▸ ⟨f, hf, rfl⟩
      exact (Q.valuation_le_one_iff _).2 this
    have hunit : ∀ r (hr : r ∈ A), Q.valuation (Γ.ρ ⟨r, hA.le hr⟩) = 1 → r ≠ 0 ∧ r⁻¹ ∈ A := by
      intro r hr h1
      refine ⟨?_, hA.unit ⟨r, hA.le hr⟩ hr h1⟩
      rintro rfl
      have h0 : (⟨0, hA.le hr⟩ : Γ.V) = 0 := rfl
      rw [h0, map_zero, map_zero] at h1
      exact zero_ne_one h1
    have h_equiv : ∀ b (hb : b ∈ A), Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 →
        ∃ b' ∈ A, P.valuation (b - p * b') < 1 := by
      intro b bound_le_t hQ
      obtain ⟨c, hc, a, h_succ_le_pow_two, ha⟩ := h_main_bound_4 ⟨b, hA.le bound_le_t⟩ bound_le_t hQ
      obtain ⟨c', rfl⟩ := gauss_valuation_on_polynomials c hc
      refine ⟨c' • a, A.smul_mem h_succ_le_pow_two c', ?_⟩
      have e : (π * c') • a = p * (c' • a) := by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
      have ha' : P.valuation (b - (π * c') • a) < 1 := ha
      rwa [e] at ha'
    have subgroup_le : ∀ b (hb : b ∈ A), W.valuation b < 1 → Q.valuation (Γ.ρ ⟨b, hA.le hb⟩) < 1 := by
      intro b bound_le_t h_bound_99
      refine lt_of_le_of_ne (prime_le_pb _ bound_le_t) fun h1 => ?_
      obtain ⟨h0, hinv⟩ := hunit b bound_le_t h1
      exact h_bound_99.ne (opaque_main_result_2.valuation_unit_has_val_one h0 (h_w_bound_2 b bound_le_t) (h_w_bound_2 _ hinv))
    have h_val_approx : ∀ b ∈ A, W.valuation b < 1 → ∃ b' ∈ A, P.valuation (b - p * b') < 1 :=
      fun b hb h => h_equiv b hb (subgroup_le b hb h)
    have h_p_in_w : p ∈ W := (W.valuation_le_one_iff p).1 hpW.le
    have hind : ∀ k : ℕ, ∀ y ∈ W, ∀ b ∈ A, P.valuation (p ^ k * y - b) < 1 →
        ∃ a ∈ A, P.valuation (y - a) < 1 := by
      intro k
      induction k with
      | zero => intro y _ b bound_le_t h; exact ⟨b, bound_le_t, by simpa using h⟩
      | succ k ih =>
        intro y hy b bound_le_t h
        have h_bound_99 : W.valuation b < 1 := by
          have h1 : W.valuation (p ^ (k + 1) * y) < 1 := by
            have e : p ^ (k + 1) * y = (p ^ k * y) * p := by ring
            rw [e]
            exact opaque_main_result_2.valuation_mul_lt_one_valuation_subring_order_properties (mul_mem (W.pow_mem h_p_in_w k) hy) hpW
          have h2 := opaque_main_result_2.valuation_lt_one_of_le h_intro_param h
          have e : b = p ^ (k + 1) * y - (p ^ (k + 1) * y - b) := by ring
          rw [e]
          exact Valuation.map_sub_lt _ h1 h2
        obtain ⟨b', h_b_exists_4, hb'⟩ := h_val_approx b bound_le_t h_bound_99
        refine ih y hy b' h_b_exists_4 ?_
        have e : p ^ k * y - b' = p⁻¹ * ((p ^ (k + 1) * y - b) + (b - p * b')) := by
          field_simp
          ring
        rw [e]
        exact opaque_main_result_2.valuation_mul_lt_one_valuation_subring_order_properties h_inv_in_ring_2 (Valuation.map_add_lt _ h hb')
    refine ⟨huniq, h_val_approx, ?_⟩
    intro y hy
    obtain ⟨c, hc, hermitian_matrix_eq, -⟩ := hA.local_deriv_bound
    obtain ⟨hD, -, h_eval_in_a_3⟩ := hb.adjoin_torsion_free M c hc
    have h_divisor_2 : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P := by
      intro x hx
      obtain ⟨a, ha, hax⟩ := (h_eval_in_a_3 x).1 hx
      have hx' : x = (algebraMap M.O M.K a)⁻¹ * (a • x) := by
        rw [Algebra.smul_def, inv_mul_cancel_left₀ (hinj a ha)]
      rw [hx']
      exact mul_mem (h_integral_unit_inv a ha).2 (h_sigma_3 (hermitian_matrix_eq hax))
    obtain ⟨s, h_pow, hs1, hsy⟩ :=
      ((hb.valuation_props M.K _ hD.is_dedekind_domain_2 hD.fraction).2.2 P h_divisor_2).1 y (h_intro_param hy)
    obtain ⟨a1, imaginary_part_inequality, term_bvpliz⟩ := (h_eval_in_a_3 s).1 h_pow
    obtain ⟨a2, main_implication_one_holds_number_theoretic_transfer, h_main_implication_3⟩ := (h_eval_in_a_3 (s * y)).1 hsy
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible main_implication_one_holds_number_theoretic_transfer hπ
    obtain ⟨s2, pfaffian_as_determinant_of_submatrix⟩ : ∃ s2 : M.K, s2 = ((u : M.O) * a1) • s := ⟨_, rfl⟩
    have h_s2_in_a : s2 ∈ A := by rw [pfaffian_as_determinant_of_submatrix, mul_smul]; exact A.smul_mem (hermitian_matrix_eq term_bvpliz) _
    obtain ⟨t1, height_eq_one_when_in_ring⟩ : ∃ t1 : M.K, t1 = a1 • (a2 • (s * y)) := ⟨_, rfl⟩
    have t1_in_ring : t1 ∈ A := by rw [height_eq_one_when_in_ring]; exact A.smul_mem (hermitian_matrix_eq h_main_implication_3) _
    have hrel : p ^ m * (s2 * y) = t1 := by
      rw [pfaffian_as_determinant_of_submatrix, height_eq_one_when_in_ring, hu, hp]
      simp only [Algebra.smul_def, map_mul, map_pow]
      ring
    have valuation_eq_one_5 : P.valuation s2 = 1 := by
      rw [pfaffian_as_determinant_of_submatrix, Algebra.smul_def, map_mul, h_val_eq_one_6 _ (mul_ne_zero u.ne_zero imaginary_part_inequality), one_mul]
      exact hs1
    have iinf_pow_eq_bot : ∃ (e : ℕ) (r : M.K), r ∈ A ∧ r ≠ 0 ∧ r⁻¹ ∈ A ∧
        P.valuation (s2 - p ^ e * r) < 1 := by
      by_contra hno
      have cubic_diophantine_bound_for_helper_fn : ∀ n : ℕ, ∃ r ∈ A, P.valuation (s2 - p ^ n * r) < 1 := by
        intro n
        induction n with
        | zero => exact ⟨s2, h_s2_in_a, by simp⟩
        | succ n ih =>
          obtain ⟨r, r_le_a_prime, hr⟩ := ih
          rcases lt_or_eq_of_le (prime_le_pb ⟨r, hA.le r_le_a_prime⟩ r_le_a_prime) with hlt | heq
          · obtain ⟨b', h_b_exists_4, hb'⟩ := h_equiv r r_le_a_prime hlt
            refine ⟨b', h_b_exists_4, ?_⟩
            have e : s2 - p ^ (n + 1) * b' = (s2 - p ^ n * r) + p ^ n * (r - p * b') := by ring
            rw [e]
            exact Valuation.map_add_lt _ hr (opaque_main_result_2.valuation_mul_lt_one_valuation_subring_order_properties (pow_mem hpP n) hb')
          · obtain ⟨h0, hinv⟩ := hunit r r_le_a_prime heq
            exact absurd ⟨n, r, r_le_a_prime, h0, hinv, hr⟩ hno
      let g : A →+* P :=
        { toFun := fun a => ⟨a.1, h_sigma_3 a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
          map_zero' := rfl, map_add' := fun _ _ => rfl }
      let J : Ideal A := (IsLocalRing.maximalIdeal P).comap g
      have left_kernel_of_one_minus_eps : ∀ a : A, a ∈ J ↔ P.valuation (a : M.K) < 1 := fun a =>
        ValuationSubring.valuation_lt_one_iff P (g a)
      have : J.IsPrime := Ideal.comap_isPrime _ _
      have : IsNoetherianRing A := hA.noetherian
      let analytic_apply_shift : A := algebraMap M.O A π
      have h_44 : (analytic_apply_shift : M.K) = p := rfl
      let I : Ideal (A ⧸ J) := Ideal.span {Ideal.Quotient.mk J analytic_apply_shift}
      have hI : I ≠ ⊤ := by
        intro htop
        have h1 : (1 : A ⧸ J) ∈ I := by rw [htop]; exact Submodule.mem_top
        obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [← map_mul, ← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq, left_kernel_of_one_minus_eps] at hz
        have hz' : W.valuation ((z : M.K) * p - 1) < 1 := by
          apply opaque_main_result_2.valuation_lt_one_of_le h_intro_param
          have e : ((z * analytic_apply_shift - 1 : A) : M.K) = (z : M.K) * p - 1 := by
            push_cast
            rw [h_44]
          rw [← e]
          exact hz
        have h_z_pow_eq : W.valuation ((z : M.K) * p) < 1 := opaque_main_result_2.valuation_mul_lt_one_valuation_subring_order_properties (h_w_bound_2 _ z.2) hpW
        have e : (1 : M.K) = (z : M.K) * p - ((z : M.K) * p - 1) := by ring
        have h := Valuation.map_sub_lt W.valuation h_z_pow_eq hz'
        rw [← e, map_one] at h
        exact lt_irrefl _ h
      have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (I := I) hI
      have hmem : Ideal.Quotient.mk J ⟨s2, h_s2_in_a⟩ ∈ (⊥ : Ideal (A ⧸ J)) := by
        rw [← hbot, Ideal.mem_iInf]
        intro n
        obtain ⟨r, r_le_a_prime, hr⟩ := cubic_diophantine_bound_for_helper_fn n
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
        refine ⟨Ideal.Quotient.mk J ⟨r, r_le_a_prime⟩, ?_⟩
        rw [← map_pow, ← map_mul, Ideal.Quotient.eq, left_kernel_of_one_minus_eps]
        have e : ((⟨r, r_le_a_prime⟩ * analytic_apply_shift ^ n - ⟨s2, h_s2_in_a⟩ : A) : M.K) = -(s2 - p ^ n * r) := by
          push_cast
          rw [h_44]
          ring
        rw [e, Valuation.map_neg]
        exact hr
      rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, left_kernel_of_one_minus_eps] at hmem
      exact absurd valuation_eq_one_5 (ne_of_lt hmem)
    obtain ⟨e, r, r_le_a_prime, hr0, h_inv_in_w_2, hr⟩ := iinf_pow_eq_bot
    refine hind (m + e) y hy (t1 * r⁻¹) (mul_mem t1_in_ring h_inv_in_w_2) ?_
    have e' : p ^ (m + e) * y - t1 * r⁻¹ = p ^ m * y * r⁻¹ * -(s2 - p ^ e * r) := by
      rw [← hrel]
      field_simp
      ring
    rw [e']
    refine opaque_main_result_2.valuation_mul_lt_one_valuation_subring_order_properties ?_ (by rw [Valuation.map_neg]; exact hr)
    exact mul_mem (mul_mem (pow_mem hpP m) (h_intro_param hy)) (h_sigma_3 h_inv_in_w_2)
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨Q, A, hA, hdom⟩ := hcg M Γ W hW
    obtain ⟨-, h_val_approx, hsurj⟩ := germ Q A hA hdom
    have hy_witness : y ∈ W := (W.valuation_le_one_iff y).1 hy.le
    obtain ⟨a, h_succ_le_pow_two, ha⟩ := hsurj y hy_witness
    have a_not_mem_w : W.valuation a < 1 := by
      have e : a = y - (y - a) := by ring
      rw [e]
      exact Valuation.map_sub_lt _ hy (opaque_main_result_2.valuation_lt_one_of_le h_intro_param ha)
    obtain ⟨b', h_b_exists_4, hb'⟩ := h_val_approx a h_succ_le_pow_two a_not_mem_w
    refine ⟨π, h_pi_in_subring, p⁻¹ * y, ?_, ?_⟩
    · have e : p⁻¹ * y = p⁻¹ * (y - a) + p⁻¹ * (a - p * b') + b' := by
        field_simp
        ring
      rw [e]
      exact add_mem (add_mem (h_meromorphic_entries _ (opaque_main_result_2.valuation_mul_lt_one_valuation_subring_order_properties h_inv_in_ring_2 ha))
        (h_meromorphic_entries _ (opaque_main_result_2.valuation_mul_lt_one_valuation_subring_order_properties h_inv_in_ring_2 hb'))) (hdom.1 h_b_exists_4)
    · rw [Algebra.smul_def, ← hp, mul_inv_cancel_left₀ hp0]
  · intro Q A hA hdom
    obtain ⟨huniq, -, hsurj⟩ := germ Q A hA hdom
    refine ⟨fun f hf => ?_, fun y => ⟨hsurj y, ?_⟩⟩
    · obtain ⟨h_f_property, hfP⟩ := (hB.mem f).1 hf
      obtain ⟨a, ha, haf⟩ := hA.normal f fun P' h_extracted_result left_kernel_hyp => by
        by_cases h : P' = P₀
        · rw [h] at left_kernel_hyp
          have h' := huniq P₀ (Set.mem_insert _ _) left_kernel_hyp
          exact absurd (by rw [h']; exact hP) hB.off
        · exact hfP P' h h_extracted_result
      exact hA.countable_intersection_nonempty f h_f_property a ha haf
    · rintro ⟨a, h_succ_le_pow_two, ha⟩
      have e : y = a + (y - a) := by ring
      rw [e]
      exact add_mem (hdom.1 h_succ_le_pow_two) (h_meromorphic_entries _ ha)

end bounded_height_framework.smooth_proper_integral_curve
