import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

open Module IntermediateField
open scoped LaurentSeries

theorem hahn_series_order_preserved_under_equiv {k : Type} [Field k] {μ : kˣ} {Φ : k⸨X⸩ ≃ₐ[k] k⸨X⸩}
    (h : integral_covering_and_lifting.graded_automorphism μ Φ) (y : k⸨X⸩) : (Φ y).order = y.order := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  obtain ⟨h1, h2⟩ := h y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
  exact (HahnSeries.order_le_of_coeff_ne_zero (h2 ▸ mul_ne_zero (Units.ne_zero _)
    (HahnSeries.coeff_order_eq_zero.not.2 hy))).antisymm (not_lt.1 fun hlt =>
      (map_ne_zero Φ).2 hy (HahnSeries.coeff_order_eq_zero.1 (h1 _ hlt)))

theorem alg_hom_commutes_with_smul {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (a : k)
    (f : K) : j (a • f) = a • j f := by
  rw [Algebra.smul_def, map_mul, j.commutes, integral_covering_and_lifting.smul_eq_algebraMap_mul]

theorem adjoin_inv_eq_adjoin_field_extension_valuation {k K : Type} [Field k] [Field K] [Algebra k K] (x : K) : k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k x⁻¹)))

theorem hahn_series_inverse_order_and_coeff {k : Type} [Field k] {x : k⸨X⸩} (hx : x ≠ 0) :
    x⁻¹.order = -x.order ∧ x.coeff x.order * x⁻¹.coeff x⁻¹.order = 1 := by
  have h0 : x⁻¹ ≠ 0 := inv_ne_zero hx
  have e := HahnSeries.order_mul hx h0
  rw [mul_inv_cancel₀ hx, HahnSeries.order_one] at e
  refine ⟨by omega, ?_⟩
  have := HahnSeries.coeff_mul_order_add_order x x⁻¹
  rw [mul_inv_cancel₀ hx, ← e, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq] at this
  simpa using this.symm

theorem finite_dim_from_order_set {k V : Type} [Field k] [AddCommGroup V] [Module k V] (ι : V →+ k⸨X⸩)
    (hι : Function.Injective ι) (hs : ∀ (a : k) v, ι (a • v) = a • ι v) (W : Submodule k V)
    (h : {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.Finite) :
    FiniteDimensional k W ∧ finrank k W = {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.ncard := by
  generalize hn : {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n}.ncard = n
  induction n generalizing W with
  | zero =>
    obtain rfl : W = ⊥ := (Submodule.eq_bot_iff _).2 fun v frame_derivative_formula => by_contra fun h0 =>
      ((Set.ncard_eq_zero h).1 hn).subset ⟨v, frame_derivative_formula, h0, rfl⟩
    exact ⟨inferInstance, finrank_bot k V⟩
  | succ n ih =>
    obtain ⟨_, ⟨w, hw, hw0, rfl⟩, exists_orthogonal_nilpotent_element⟩ :=
      Set.exists_min_image _ id h (Set.nonempty_of_ncard_ne_zero (by omega))
    have ne : ∀ v ≠ 0, ι v ≠ 0 := fun v frame_derivative_formula h0 => frame_derivative_formula (hι (h0.trans ι.map_zero.symm))
    let l : V →ₗ[k] k :=
      { toFun := fun v => (ι v).coeff (ι w).order, map_add' := by simp, map_smul' := by simp [hs] }
    have hl : l w ≠ 0 := HahnSeries.coeff_order_eq_zero.not.2 (ne w hw0)
    have hS : {n : ℤ | ∃ v ∈ W ⊓ LinearMap.ker l, v ≠ 0 ∧ (ι v).order = n} =
        {n : ℤ | ∃ v ∈ W, v ≠ 0 ∧ (ι v).order = n} \ {(ι w).order} := by
      ext m
      constructor
      · rintro ⟨v, ⟨frame_derivative_formula, hv'⟩, h0, rfl⟩
        exact ⟨⟨v, frame_derivative_formula, h0, rfl⟩, fun e => ne v h0 (HahnSeries.coeff_order_eq_zero.1 (e ▸ hv'))⟩
      · rintro ⟨⟨v, frame_derivative_formula, h0, rfl⟩, e⟩
        exact ⟨v, ⟨frame_derivative_formula, HahnSeries.coeff_eq_zero_of_lt_order
          (lt_of_le_of_ne (exists_orthogonal_nilpotent_element _ ⟨v, frame_derivative_formula, h0, rfl⟩) (Ne.symm e))⟩, h0, rfl⟩
    obtain ⟨_, hf⟩ := ih (W ⊓ LinearMap.ker l) (hS ▸ h.sdiff) (by
      rw [hS, Set.ncard_sdiff_singleton_of_mem (by exact ⟨w, hw, hw0, rfl⟩), hn]; rfl)
    have hW : W = W ⊓ LinearMap.ker l ⊔ k ∙ w := by
      refine le_antisymm (fun v frame_derivative_formula => Submodule.mem_sup.2 ⟨v - (l v / l w) • w,
        Submodule.mem_inf.2 ⟨W.sub_mem frame_derivative_formula (W.smul_mem _ hw), ?_⟩, _,
        Submodule.smul_mem _ (l v / l w) (Submodule.mem_span_singleton_self w), by simp⟩)
        (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).2 hw))
      simp [hl]
    have key := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ LinearMap.ker l) (k ∙ w)
    rw [((Submodule.disjoint_span_singleton' hw0).2 fun e => hl (Submodule.mem_inf.1 e).2).eq_bot,
      finrank_bot, finrank_span_singleton hw0, hf, ← hW] at key
    exact ⟨hW ▸ inferInstance, key⟩

def bounded_pole_submodule {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (d : ℕ) :
    Submodule k K where
  carrier := {f | height_bound_conjectures_2.Field.field_membership_via_valuation_subring j f ∧ ∀ n < -(d : ℤ), (j f).coeff n = 0}
  add_mem' := fun ha hb => ⟨fun P hP hz => add_mem (ha.1 P hP hz) (hb.1 P hP hz), fun n hn => by
    rw [map_add, HahnSeries.coeff_add, ha.2 n hn, hb.2 n hn, add_zero]⟩
  zero_mem' := ⟨fun P _ _ => zero_mem P, fun n _ => by rw [map_zero, HahnSeries.coeff_zero]⟩
  smul_mem' := fun a f hf => ⟨fun P hP hz => Algebra.smul_def a f ▸ mul_mem (hP a) (hf.1 P hP hz),
    fun n hn => by rw [alg_hom_commutes_with_smul, HahnSeries.coeff_smul, hf.2 n hn, smul_zero]⟩

theorem bounded_pole_submodule_dim_formula {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (c : integral_covering_and_lifting.coefficient_bundle.pair_with_step_bound) (j : K →ₐ[k] k⸨X⸩)
    (hP : ∀ y, y ∈ valuation_adjoin_subalgebra j ↔ ∃ f, height_bound_conjectures_2.Field.field_membership_via_valuation_subring j f ∧ j f = y)
    (hg : differential_operator_structure.order_gap_property g (valuation_adjoin_subalgebra j)) {d : ℕ} (hd : 2 * g ≤ d) :
    FiniteDimensional k (bounded_pole_submodule j d) ∧ finrank k (bounded_pole_submodule j d) + g = d + 1 ∧
      ∃ f ∈ bounded_pole_submodule j d, integral_covering_and_lifting.leading_term_at_k d (j f) := by
  obtain ⟨C, hC, -, hr⟩ := (c.height_with_iff.h_order_valuation k g _).1 hg.1 hg.2
  have hm : ∀ i ≥ 2 * g, C.f i ∈ valuation_adjoin_subalgebra j ∧ integral_covering_and_lifting.leading_term_at_k i (C.f i) :=
    fun i hi => ⟨hr ▸ Algebra.subset_adjoin ⟨i, rfl⟩, (c.height_with_iff.ring_span_char k g C hC).2.1 i hi⟩
  set G := {n : ℕ | ∀ f ∈ valuation_adjoin_subalgebra j, f.order ≠ -n}
  have hG : G ⊆ Set.Iic d := fun i hi => Set.mem_Iic.2 <| not_lt.1 fun hl => by
    obtain ⟨h1, h2, h3⟩ := hm i (hd.trans hl.le)
    have h0 : (C.f i).coeff (-i) ≠ 0 := h2 ▸ one_ne_zero
    exact hi _ h1 (le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h0)).2 h3))
  have ho : {n : ℤ | ∃ v ∈ bounded_pole_submodule j d, v ≠ 0 ∧ (j v).order = n} =
      (fun i : ℕ => -(i : ℤ)) '' (Set.Iic d \ G) := by
    ext n
    constructor
    · rintro ⟨v, frame_derivative_formula, h0, rfl⟩
      have h1 := hg.1 _ ((hP _).2 ⟨v, frame_derivative_formula.1, rfl⟩)
      have h2 := (HahnSeries.le_order_iff_forall ((map_ne_zero j).2 h0)).2 frame_derivative_formula.2
      exact ⟨(-(j v).order).toNat, ⟨Set.mem_Iic.2 (by omega),
        fun H => H _ ((hP _).2 ⟨v, frame_derivative_formula.1, rfl⟩) (by omega)⟩, by simp only; omega⟩
    · rintro ⟨i, ⟨hi, H⟩, rfl⟩
      obtain ⟨y, hy, h0, hn⟩ : ∃ y ∈ valuation_adjoin_subalgebra j, y ≠ 0 ∧ y.order = -i := by
        rcases i.eq_zero_or_pos with rfl | hi
        · exact ⟨1, one_mem _, one_ne_zero, by simp⟩
        by_contra! H'
        refine H fun y hy e => H' y hy ?_ e
        rintro rfl
        simp only [HahnSeries.order_zero] at e
        omega
      obtain ⟨f, hf, rfl⟩ := (hP y).1 hy
      have := Set.mem_Iic.1 hi
      exact ⟨f, ⟨hf, fun n h => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩,
        (map_ne_zero j).1 h0, hn⟩
  obtain ⟨h1, h2⟩ := finite_dim_from_order_set (j : K →+ k⸨X⸩) j.injective (alg_hom_commutes_with_smul j)
    (bounded_pole_submodule j d) (ho ▸ ((Set.finite_Iic d).subset Set.sdiff_subset).image _)
  refine ⟨h1, ?_, ?_⟩
  · have h3 : G.ncard = g := by rw [Set.ncard_def, hg.2]; rfl
    rw [h2.trans (congrArg _ ho),
      Set.ncard_image_of_injective _ fun a b h => by simpa using h, ← h3,
      Set.ncard_sdiff_add_ncard_of_subset hG (Set.finite_Iic d), Set.ncard_Iic_nat]
  · obtain ⟨f, hf, e⟩ := (hP _).1 (hm d hd).1
    exact ⟨f, ⟨hf, e ▸ (hm d hd).2.2⟩, e ▸ (hm d hd).2⟩

theorem main_result_92 : prop_def_3 := by
  intro monomial_power_basis sd F K _ _ _ _ g w O j hO hg ht V φ hk
  obtain ⟨κ, L, _, _, _, ρ, hV, hon, hc, g_in_closure, hnc, total_coeff_degree⟩ := hk
  let red : ∀ ψ : V, ρ ψ ∉ (algebraMap κ L).range → finrank κ⟮ρ ψ⟯ L = finrank F⟮ψ.1⟯ K →
      height_bound_conjectures_2.Field.extension_data_valuation_ring_integral_closure F K g := fun ψ h1 h2 =>
    { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := ψ,
      mem := fun a => ⟨hO a, hV a⟩, surjective_cover := hon, constants := hc, genus_2 := ⟨hg, g_in_closure⟩,
      regular := ⟨h1, h2⟩ }
  have tale_quotient_properties := monomial_power_basis.regular F K g (red φ hnc total_coeff_degree)
  have hz : ∀ f : V, ρ f = 0 ↔ V.valuation f.1 < 1 := tale_quotient_properties.2.1
  have complex_sign_to_zmod2 : ∀ f : K, ∃ a : F, V.valuation f = V.valuation (algebraMap F K a) := tale_quotient_properties.2.2.1
  have h_subring_refinement : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := fun a => (hV a).trans (hO a).symm
  have : Finite κ := tale_quotient_properties.1
  have phi_bound : ρ φ ≠ 0 := fun h => hnc ⟨0, by rw [h, map_zero]⟩
  have h_phi_eq_sum : V.valuation φ.1 = 1 :=
    le_antisymm ((V.valuation_le_one_iff _).2 φ.2) (not_lt.1 fun h => phi_bound ((hz φ).2 h))
  have phi_injective_3 : φ.1 ≠ 0 := fun h => by simp [h] at h_phi_eq_sum
  have hinv : φ.1⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by rw [map_inv₀, h_phi_eq_sum, inv_one])
  let φ' : V := ⟨φ.1⁻¹, hinv⟩
  have h_one_le_rho : ρ φ' = (ρ φ)⁻¹ := eq_inv_of_mul_eq_one_right (by
    rw [← map_mul, ← map_one ρ]; congr 1; exact Subtype.ext (mul_inv_cancel₀ phi_injective_3))
  have nonunit_shift_result : ρ φ' ∉ (algebraMap κ L).range := fun ⟨c, e⟩ =>
    hnc ⟨c⁻¹, by rw [map_inv₀, e, h_one_le_rho, inv_inv]⟩
  have h_deriv_degree_le : finrank κ⟮ρ φ'⟯ L = finrank F⟮φ'.1⟯ K := by
    rw [h_one_le_rho]
    show finrank κ⟮(ρ φ)⁻¹⟯ L = finrank F⟮φ.1⁻¹⟯ K
    rw [adjoin_inv_eq_adjoin_field_extension_valuation, adjoin_inv_eq_adjoin_field_extension_valuation]
    exact total_coeff_degree
  obtain ⟨ψ, h1, h2, hfin⟩ : ∃ (ψ : V) (h1 : ρ ψ ∉ (algebraMap κ L).range)
      (h2 : finrank κ⟮ρ ψ⟯ L = finrank F⟮ψ.1⟯ K), (red ψ h1 h2).finite_generation_condition j := by
    by_cases hA : 0 ≤ (j φ.1).order ∧ (j φ.1).coeff 0 ∈ O
    · exact ⟨φ, hnc, total_coeff_degree, ht, hA.1, hA.2⟩
    refine ⟨φ', nonunit_shift_result, h_deriv_degree_le, ht, ?_⟩
    have hx : j φ.1 ≠ 0 := (map_ne_zero j).2 phi_injective_3
    obtain ⟨e1, e2⟩ := hahn_series_inverse_order_and_coeff hx
    have hj' : j φ'.1 = (j φ.1)⁻¹ := map_inv₀ j _
    show 0 ≤ (j φ'.1).order ∧ (j φ'.1).coeff 0 ∈ O
    rw [hj']
    by_cases hneg : (j φ.1).order < 0
    · have hp : 0 < (j φ.1)⁻¹.order := by omega
      exact ⟨hp.le, by rw [HahnSeries.coeff_eq_zero_of_lt_order hp]; exact O.zero_mem⟩
    · have h0 : 0 ≤ (j φ.1).order := not_lt.1 hneg
      have hc0 : (j φ.1).coeff 0 ∉ O := fun h => hA ⟨h0, h⟩
      have kernel_nonzero : (j φ.1).coeff 0 ≠ 0 := fun h => hc0 (h ▸ O.zero_mem)
      have ho : (j φ.1).order = 0 := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero kernel_nonzero) h0
      rw [ho, neg_zero] at e1
      rw [ho, e1] at e2
      refine ⟨e1.ge, ?_⟩
      rw [eq_inv_of_mul_eq_one_right e2]
      exact (O.mem_or_inv_mem _).resolve_left hc0
  obtain ⟨μ, Φ, τ, j', hΦ, hτ, hj', h_k_exists⟩ : ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (τ : O.toSubring →+* κ)
      (j' : L →ₐ[κ] κ⸨X⸩), integral_covering_and_lifting.graded_automorphism μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
      ∀ f : V, height_bound_conjectures_2.Field.field_membership_via_valuation_subring j f.1 → height_bound_conjectures_2.Field.field_membership_via_valuation_subring j' (ρ f) ∧
        ∃ y : (O.toSubring)⸨X⸩, y.map O.toSubring.subtype = Φ (j f.1) ∧ y.map τ = j' (ρ f) :=
    monomial_power_basis.expansion F K g (red ψ h1 h2) j hfin
  have : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  have existence_of_differentiable_determinant_function : ∀ b : O.toSubring, τ b ≠ 0 → (b : F)⁻¹ ∈ O := fun b hb => by
    have hu : IsUnit b := by
      by_contra h
      exact hb (((IsLocalRing.ker_eq_maximalIdeal τ hτ).symm ▸
        (IsLocalRing.mem_maximalIdeal b).2 h : b ∈ RingHom.ker τ))
    obtain ⟨v, frame_derivative_formula⟩ := hu.exists_right_inv
    have e : (b : F) * v = 1 := by exact_mod_cast congrArg Subtype.val frame_derivative_formula
    rw [← eq_inv_of_mul_eq_one_right e]
    exact v.2
  have co_intertwining : ∀ (f : K) (a : F) n, (Φ (j (a • f))).coeff n = a * (Φ (j f)).coeff n := fun f a n => by
    rw [alg_hom_commutes_with_smul, integral_covering_and_lifting.alg_equiv_smul, integral_covering_and_lifting.smul_eq_algebraMap_mul,
      integral_covering_and_lifting.hahn_algebra_map_single_zero, HahnSeries.coeff_single_zero_mul]
  have h_deg : ∀ (f : V) (y : (O.toSubring)⸨X⸩), y.map O.toSubring.subtype = Φ (j f.1) →
      ∀ n, (y.coeff n : F) = (Φ (j f.1)).coeff n := fun f y hy n => by
    rw [← hy, HahnSeries.map_coeff]
    rfl
  refine ⟨μ, Φ, hΦ, fun f hf => ⟨fun h_f_property n => ?_, fun hc1 => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨-, y, hy, -⟩ := h_k_exists ⟨f, h_f_property⟩ hf
    rw [← h_deg _ y hy n]
    exact (hO _).1 (y.coeff n).2
  · by_contra h_f_property
    have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => h_f_property (h ▸ V.zero_mem)
    obtain ⟨a, ha⟩ := complex_sign_to_zmod2 f
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_eq_zero] at ha
      exact rational_in_zmultiples_implies_zero ha
    have h_aeval_integral : a ∉ O := fun h => h_f_property ((V.valuation_le_one_iff f).1
      (ha.trans_le ((V.valuation_le_one_iff _).2 ((h_subring_refinement a).2 h))))
    have hb : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left h_aeval_integral
    have norm_le_one_2 : V.valuation (a⁻¹ • f) = 1 := by
      rw [Algebra.smul_def, map_mul, ha, map_inv₀, map_inv₀, inv_mul_cancel₀]
      exact (map_ne_zero _).2 ((map_ne_zero _).2 ha0)
    have h_not_in_ideal_2 : a⁻¹ • f ∈ V := (V.valuation_le_one_iff _).1 norm_le_one_2.le
    have h_field_membership_3 : height_bound_conjectures_2.Field.field_membership_via_valuation_subring j (a⁻¹ • f) := fun P hP hz' => by
      rw [Algebra.smul_def]
      exact mul_mem (hP _) (hf P hP hz')
    obtain ⟨-, y, hy, hy'⟩ := h_k_exists ⟨_, h_not_in_ideal_2⟩ h_field_membership_3
    have comm_cond : τ ⟨a⁻¹, hb⟩ = 0 := by
      by_contra H
      exact h_aeval_integral (by simpa using existence_of_differentiable_determinant_function _ H)
    have house_zero_eq_zero_house_function_and_theta_polynomials : j' (ρ ⟨_, h_not_in_ideal_2⟩) = 0 := by
      rw [← hy']
      ext n
      have e2 : y.coeff n = ⟨a⁻¹, hb⟩ * ⟨_, (hO _).2 (hc1 n)⟩ := Subtype.ext (by
        rw [h_deg _ y hy n]
        exact co_intertwining f a⁻¹ n)
      rw [HahnSeries.map_coeff, e2, map_mul, comm_cond, zero_mul]
      rfl
    exact ((hz ⟨_, h_not_in_ideal_2⟩).1 ((map_eq_zero j').1 house_zero_eq_zero_house_function_and_theta_polynomials)).ne norm_le_one_2
  · have c := monomial_power_basis.cells
    have hPK := (monomial_power_basis.main_hypotheses_bundle F K g j hg ht).1
    have hPL := (monomial_power_basis.main_hypotheses_bundle κ L g j' g_in_closure hj').1
    obtain ⟨hfK, eK, -⟩ := bounded_pole_submodule_dim_formula c j hPK (monomial_power_basis.cardinality_delta_norm_bounds F K g j hg ht).1 hn
    obtain ⟨_, eL, z, z_not_in_lattice, hm⟩ :=
      bounded_pole_submodule_dim_formula c j' hPL (monomial_power_basis.cardinality_delta_norm_bounds κ L g j' g_in_closure hj').1 hn
    obtain ⟨W, hW, hdim⟩ : ∃ W : Submodule κ L,
        (W : Set L) = ρ '' {f : V | f.1 ∈ bounded_pole_submodule j n} ∧
          finrank κ W = finrank F (bounded_pole_submodule j n) :=
      monomial_power_basis.quotient_trdeg F K g (red ψ h1 h2) _ hfK
    have low : ∀ {f : V} {y : (O.toSubring)⸨X⸩}, f.1 ∈ bounded_pole_submodule j n →
        y.map O.toSubring.subtype = Φ (j f.1) → ∀ m < -(n : ℤ), y.coeff m = 0 :=
      fun hf hy m hm => Subtype.ext ((h_deg _ _ hy m).trans ((hΦ _ _ hf.2).1 m hm))
    have key : W = bounded_pole_submodule j' n := by
      refine Submodule.eq_of_le_of_finrank_eq (fun x hx => ?_) (by omega)
      obtain ⟨f, hf, rfl⟩ := hW.le hx
      obtain ⟨h, y, hy, hy'⟩ := h_k_exists f hf.1
      exact ⟨h, fun m hm => by rw [← hy', HahnSeries.map_coeff, low hf hy m hm, map_zero]⟩
    obtain ⟨f, hf, rfl⟩ := hW.le (key.ge z_not_in_lattice)
    obtain ⟨-, y, hy, hy'⟩ := h_k_exists f hf.1
    have hτ1 : τ (y.coeff (-(n : ℤ))) = 1 := by rw [← HahnSeries.map_coeff, hy', hm.1]
    have hb := existence_of_differentiable_determinant_function _ (by rw [hτ1]; exact one_ne_zero)
    have corollary_Q : (y.coeff (-(n : ℤ)) : F) ≠ 0 := fun h => by
      have e : y.coeff (-(n : ℤ)) = 0 := Subtype.ext h
      rw [e, map_zero] at hτ1
      exact zero_ne_one hτ1
    set b : F := (y.coeff (-(n : ℤ)) : F)⁻¹
    have h_f_property : b • f.1 ∈ V := by
      rw [Algebra.smul_def]
      exact mul_mem ((h_subring_refinement b).2 hb) f.2
    have hoff : height_bound_conjectures_2.Field.field_membership_via_valuation_subring j (b • f.1) := fun P hP hz' => by
      rw [Algebra.smul_def]
      exact mul_mem (hP _) (hf.1 P hP hz')
    let f₂ : V := ⟨b • f.1, h_f_property⟩
    have norm_inv_two_complex_le_one : ∀ m, (Φ (j f₂.1)).coeff m = b * (y.coeff m : F) := fun m => by
      show (Φ (j (b • f.1))).coeff m = _
      rw [co_intertwining, h_deg _ y hy m]
    have coeff_neg_eq_zero : ∀ m < -(n : ℤ), (Φ (j f₂.1)).coeff m = 0 := fun m hm => by
      rw [norm_inv_two_complex_le_one, low hf hy m hm]
      simp
    have h_preimage_top_2 : (Φ (j f₂.1)).coeff (-(n : ℤ)) = 1 := by
      rw [norm_inv_two_complex_le_one]
      exact inv_mul_cancel₀ corollary_Q
    have hne2 : (Φ (j f₂.1)).coeff (-(n : ℤ)) ≠ 0 := h_preimage_top_2 ▸ one_ne_zero
    have second_component_2 : (Φ (j f₂.1)).order = -(n : ℤ) := le_antisymm
      (HahnSeries.order_le_of_coeff_ne_zero hne2)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hne2)).2 coeff_neg_eq_zero)
    refine ⟨f₂, hoff, second_component_2, by rw [HahnSeries.leadingCoeff_eq, second_component_2, h_preimage_top_2], fun quadratic_form_real_part_nonnegativity => ?_⟩
    obtain ⟨h_y_bound_2, y₂, hy₂, h_y2_prop⟩ := h_k_exists f₂ hoff
    have h_coeff_eq_13 : ∀ m, (y₂.coeff m : F) = (Φ (j f₂.1)).coeff m := h_deg _ _ hy₂
    have hc3 : ∀ m, (j' (ρ f₂)).coeff m = τ (y₂.coeff m) := fun m => by
      rw [← h_y2_prop, HahnSeries.map_coeff]
    have h_coeff_zero_9 : ∀ m < -(n : ℤ), (j' (ρ f₂)).coeff m = 0 := fun m hm => by
      rw [hc3, show y₂.coeff m = 0 from Subtype.ext ((h_coeff_eq_13 m).trans (coeff_neg_eq_zero m hm)), map_zero]
    have coeff_neg_n_eq_one : (j' (ρ f₂)).coeff (-(n : ℤ)) = 1 := by
      rw [hc3, show y₂.coeff (-(n : ℤ)) = 1 from Subtype.ext ((h_coeff_eq_13 _).trans h_preimage_top_2), map_one]
    have h_valid_configuration : (j' (ρ f₂)).coeff (-(n : ℤ)) ≠ 0 := coeff_neg_n_eq_one ▸ one_ne_zero
    have h_order_eq_5 : (j' (ρ f₂)).order = -(n : ℤ) := le_antisymm
      (HahnSeries.order_le_of_coeff_ne_zero h_valid_configuration)
      ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero h_valid_configuration)).2 h_coeff_zero_9)
    have h_submodule_inv : (j f₂.1).order = -(n : ℤ) := (hahn_series_order_preserved_under_equiv hΦ _).symm.trans second_component_2
    obtain ⟨pred_trace, tower_degree_lower_bound, -⟩ := sd κ L g j' g_in_closure hj' (ρ f₂) n h_y_bound_2 h_order_eq_5 quadratic_form_real_part_nonnegativity
    obtain ⟨-, h_log_le_linear, -⟩ := sd F K g j hg ht f₂.1 n hoff h_submodule_inv quadratic_form_real_part_nonnegativity
    exact ⟨⟨κ, L, inferInstance, inferInstance, inferInstance, ρ, hV, hon, hc, g_in_closure,
      fun ⟨c', e⟩ => pred_trace (e ▸ isAlgebraic_algebraMap c'), tower_degree_lower_bound.trans h_log_le_linear.symm⟩, hoff,
      by rw [h_submodule_inv]; omega⟩

end bounded_height_framework.smooth_proper_integral_curve
