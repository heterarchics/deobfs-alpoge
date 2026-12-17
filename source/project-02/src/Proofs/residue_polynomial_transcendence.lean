import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_prop_implication_k_holds

open Module IntermediateField NumberField Polynomial IsLocalRing
open bounded_height_framework.height_bound_conjectures_2.Field (field_membership_via_valuation_subring holds_for_all_nontrivial_derivations)
open scoped LaurentSeries

section Gauss
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

def nonzero_mod_residue (q : O[X]) : Prop := q.map (IsLocalRing.residue O) ≠ 0

theorem nonzero_mod_residue_mul {p q : O[X]} (hp : nonzero_mod_residue O p) (hq : nonzero_mod_residue O q) : nonzero_mod_residue O (p * q) := by
  unfold nonzero_mod_residue at *; rw [Polynomial.map_mul]; exact mul_ne_zero hp hq

theorem one_nonzero_mod_residue : nonzero_mod_residue O 1 := by unfold nonzero_mod_residue; simp

theorem nonzero_mod_residue_implies_nonzero {q : O[X]} (hq : nonzero_mod_residue O q) : q ≠ 0 := by
  rintro rfl; exact hq (by simp)

theorem polynomial_content_factorization_quadratic_adjoin_valuation (r : F[X]) (hr : r ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ r' : O[X],
    nonzero_mod_residue O r' ∧ r = C c * r'.map (algebraMap O F) := by
  obtain ⟨n, hn, hmax⟩ := r.support.exists_max_image (fun m => O.valuation (r.coeff m))
    (Polynomial.support_nonempty.mpr hr)
  have hc : r.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  have hcoeff : ∀ m, (C (r.coeff n)⁻¹ * r).coeff m ∈ O := by
    intro m
    rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hm : m ∈ r.support
    · have h0 : (0 : _) < O.valuation (r.coeff n) := by
        rw [zero_lt_iff, Ne, map_eq_zero]; exact hc
      exact (inv_mul_le_one₀ h0).mpr (hmax m hm)
    · rw [Polynomial.notMem_support_iff.mp hm]; simp
  have hl : C (r.coeff n)⁻¹ * r ∈ Polynomial.lifts (algebraMap O F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m; exact ⟨⟨_, hcoeff m⟩, rfl⟩
  obtain ⟨r', hr'⟩ := Polynomial.mem_lifts _ |>.mp hl
  refine ⟨r.coeff n, hc, r', ?_, ?_⟩
  · intro h
    have h1 : r'.coeff n = 1 := by
      apply Subtype.ext
      have := congrArg (fun p => p.coeff n) hr'
      simp only [Polynomial.coeff_map, coeff_C_mul] at this
      simpa [inv_mul_cancel₀ hc] using this
    have := congrArg (fun p => p.coeff n) h
    simp [h1] at this
  · rw [hr', ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end Gauss


section section_name_53
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (y : K)

theorem aeval_z_map_alpha_eq_val (q : O[X]) : aeval y (q.map (algebraMap O F)) = aeval y q :=
  Polynomial.aeval_map_algebraMap F y q

theorem aeval_nonvanishing (hy : Transcendental F y) {q : O[X]} (hq : q ≠ 0) : aeval y q ≠ 0 := by
  rw [← aeval_z_map_alpha_eq_val]
  intro h
  apply hq
  have h2 := (transcendental_iff.mp hy) _ h
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h2)

def fraction_set : Set K := {f | ∃ p q : O[X], nonzero_mod_residue O q ∧ aeval y q * f = aeval y p}

def fraction_subring_transcendental_aeval_and_integral_closure : Subring K where
  carrier := fraction_set O y
  zero_mem' := ⟨0, 1, one_nonzero_mod_residue O, by simp⟩
  one_mem' := ⟨1, 1, one_nonzero_mod_residue O, by simp⟩
  add_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * q' + p' * q, q * q', nonzero_mod_residue_mul O hq hq', ?_⟩
    simp only [map_mul, map_add]; rw [← ha, ← hb]; ring
  mul_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * p', q * q', nonzero_mod_residue_mul O hq hq', ?_⟩
    simp only [map_mul]; rw [← ha, ← hb]; ring
  neg_mem' := by
    rintro a ⟨p, q, hq, ha⟩
    exact ⟨-p, q, hq, by simp [← ha]⟩

variable {y}

def val_ev_dominated_by_const (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤) : ValuationSubring K where
  toSubring := fraction_subring_transcendental_aeval_and_integral_closure O y
  mem_or_inv_mem' := by
    intro f
    have hf : f ∈ F⟮y⟯ := by rw [htop]; trivial
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F _).mp hf
    by_cases hr : r = 0
    · left; exact ⟨0, 1, one_nonzero_mod_residue O, by simp [hr]⟩
    by_cases hs : s = 0
    · left; exact ⟨0, 1, one_nonzero_mod_residue O, by simp [hs]⟩
    obtain ⟨c, hc, r', hr', rfl⟩ := polynomial_content_factorization_quadratic_adjoin_valuation O r hr
    obtain ⟨d, hd, s', hs', rfl⟩ := polynomial_content_factorization_quadratic_adjoin_valuation O s hs
    have hr0 : aeval y r' ≠ 0 := aeval_nonvanishing O y hy (nonzero_mod_residue_implies_nonzero O hr')
    have hs0 : aeval y s' ≠ 0 := aeval_nonvanishing O y hy (nonzero_mod_residue_implies_nonzero O hs')
    have moller_character_formula : algebraMap F K d ≠ 0 := by simpa using hd
    have hc0 : algebraMap F K c ≠ 0 := by simpa using hc
    simp only [map_mul, aeval_C, aeval_z_map_alpha_eq_val]
    rcases O.mem_or_inv_mem (c / d) with h | h
    · left
      refine ⟨C ⟨c / d, h⟩ * r', s', hs', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨c / d, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (c / d) * _
      rw [map_div₀]
      field_simp
    · right
      rw [inv_div] at h
      refine ⟨C ⟨d / c, h⟩ * s', r', hr', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨d / c, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (d / c) * _
      rw [map_div₀, inv_div]
      field_simp

end section_name_53

section section_name_66
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem aeval_fin_bot_in_adjoin (p : O[X]) : aeval y p ∈ val_ev_dominated_by_const O hy htop := ⟨p, 1, one_nonzero_mod_residue O, by simp⟩

include hy htop in
theorem inverse_in_R {p : O[X]} (hp : nonzero_mod_residue O p) : (aeval y p)⁻¹ ∈ val_ev_dominated_by_const O hy htop :=
  ⟨1, p, hp, by rw [mul_inv_cancel₀ (aeval_nonvanishing O y hy (nonzero_mod_residue_implies_nonzero O hp))]; simp⟩

theorem unit_exists_in_ring {q : O[X]} (hq : nonzero_mod_residue O q) : ∃ n, IsUnit (q.coeff n) := by
  by_contra h
  push Not at h
  apply hq
  ext n
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (h n))

include hy in
theorem aeval_injective_on_F {r s : F[X]} (h : aeval y r = aeval y s) : r = s := by
  have := (transcendental_iff.mp hy) (r - s) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

include hy htop in
theorem constant_function_in_set (a : F) : algebraMap F K a ∈ val_ev_dominated_by_const O hy htop ↔ a ∈ O := by
  constructor
  · rintro ⟨p, q, hq, h⟩
    obtain ⟨n, hn⟩ := unit_exists_in_ring hq
    have h2 : C a * q.map (algebraMap O F) = p.map (algebraMap O F) := by
      apply aeval_injective_on_F hy
      rw [map_mul, aeval_C, aeval_z_map_alpha_eq_val, aeval_z_map_alpha_eq_val, ← h, mul_comm]
    have h3 := congrArg (fun r => r.coeff n) h2
    simp only [coeff_C_mul, Polynomial.coeff_map] at h3
    have frame_derivative_formula : O.valuation ((q.coeff n : O) : F) = 1 := (O.valuation_eq_one_iff _).mp hn
    rw [← O.valuation_le_one_iff]
    have h4 : O.valuation a * O.valuation ((q.coeff n : O) : F) ≤ 1 := by
      rw [← map_mul]; exact (O.valuation_le_one_iff _).mpr (by
        change a * algebraMap O F (q.coeff n) ∈ O
        rw [h3]; exact (p.coeff n).2)
    rwa [frame_derivative_formula, mul_one] at h4
  · intro ha
    exact ⟨C ⟨a, ha⟩, 1, one_nonzero_mod_residue O, by
      simp only [map_one, one_mul, aeval_C]; rfl⟩

include hy htop in
theorem aeval_in_integral_closure_lifts {r : F[X]} (hr : aeval y r ∈ val_ev_dominated_by_const O hy htop) :
    r ∈ Polynomial.lifts (algebraMap O F) := by
  by_cases h0 : r = 0
  · rw [h0]; exact (Polynomial.lifts _).zero_mem
  obtain ⟨c, hc, r', hr', rfl⟩ := polynomial_content_factorization_quadratic_adjoin_valuation O r h0
  have hc' : c ∈ O := by
    rw [← constant_function_in_set hy htop]
    have := (val_ev_dominated_by_const O hy htop).mul_mem _ _ hr (inverse_in_R hy htop hr')
    rwa [map_mul, aeval_C, aeval_z_map_alpha_eq_val, mul_assoc,
      mul_inv_cancel₀ (aeval_nonvanishing O y hy (nonzero_mod_residue_implies_nonzero O hr')), mul_one] at this
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  refine ⟨⟨c, hc'⟩ * r'.coeff n, ?_⟩
  simp [coeff_C_mul]

end section_name_66

section section_name_58
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}

def hahn_series_algebra_map_eventual_arithmetic_properties {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) : A →+* B where
  toFun a := ⟨a.1, h a.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem integral_preserved_under_subalgebra_containment_intermediate_field_integral_subalgebra {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) {f : K} (hf : IsIntegral A f) :
    IsIntegral B f :=
  IsIntegral.map_of_comp_eq (hahn_series_algebra_map_eventual_arithmetic_properties h) (RingHom.id K) (RingHom.ext fun _ => rfl) hf

variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem adjoin_singleton_integral_eq (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : convex_closure F y = Algebra.adjoin F {y}) :
    convex_closure O y = Algebra.adjoin O {y} := by
  apply le_antisymm
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin O {y}).toSubring f := hf
    have term_eshpbk : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (Algebra.adjoin F {y}).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      change aeval y q ∈ Algebra.adjoin F {y}
      rw [← aeval_z_map_alpha_eq_val, Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨_, rfl⟩
    have h_prob : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (val_ev_dominated_by_const O hy htop).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      exact aeval_fin_bot_in_adjoin hy htop q
    have hF : f ∈ convex_closure F y := integral_preserved_under_subalgebra_containment_intermediate_field_integral_subalgebra term_eshpbk hi
    have hV : IsIntegral (val_ev_dominated_by_const O hy htop) f := integral_preserved_under_subalgebra_containment_intermediate_field_integral_subalgebra h_prob hi
    obtain ⟨v, frame_derivative_formula⟩ := IsIntegrallyClosed.isIntegral_iff.mp hV
    have h_f_property : f ∈ val_ev_dominated_by_const O hy htop := by rw [← frame_derivative_formula]; exact v.2
    rw [nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, Algebra.adjoin_singleton_eq_range_aeval] at hF
    obtain ⟨r, rfl⟩ := hF
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).mp (aeval_in_integral_closure_lifts hy htop h_f_property)
    change aeval y (q.map (algebraMap O F)) ∈ _
    rw [aeval_z_map_alpha_eq_val, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  · intro f hf
    show IsIntegral (Algebra.adjoin O {y}) f
    exact isIntegral_algebraMap (x := (⟨f, hf⟩ : Algebra.adjoin O {y}))

end section_name_58

section short_element_data
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

def integral_closure_inclusion_hom : O →+* val_ev_dominated_by_const O hy htop where
  toFun a := ⟨algebraMap O K a, by
    rw [IsScalarTower.algebraMap_apply O F K]; exact (constant_function_in_set hy htop _).mpr a.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem integral_closure_hom_coeq (a : O) : (integral_closure_inclusion_hom O hy htop a).1 = algebraMap F K (a : F) := by
  change algebraMap O K a = _; rw [IsScalarTower.algebraMap_apply O F K]; rfl

theorem integral_closure_hom_is_local_hom : IsLocalHom (integral_closure_inclusion_hom O hy htop) := by
  constructor
  intro a ha
  have kernel_nonzero : (a : F) ≠ 0 := by
    intro h0
    have : integral_closure_inclusion_hom O hy htop a = 0 := by
      ext; rw [integral_closure_hom_coeq, h0]; simp
    rw [this] at ha; exact not_isUnit_zero ha
  obtain ⟨u, hu⟩ := ha
  have hinv : algebraMap F K (a : F)⁻¹ ∈ val_ev_dominated_by_const O hy htop := by
    have h1 : ((u⁻¹ : (val_ev_dominated_by_const O hy htop)ˣ) : val_ev_dominated_by_const O hy htop).1 * (integral_closure_inclusion_hom O hy htop a).1 = 1 := by
      rw [← hu]; exact congrArg Subtype.val (Units.inv_mul u)
    rw [integral_closure_hom_coeq] at h1
    rw [map_inv₀, inv_eq_of_mul_eq_one_left h1]
    exact ((u⁻¹ : (val_ev_dominated_by_const O hy htop)ˣ) : val_ev_dominated_by_const O hy htop).2
  have ha' := (constant_function_in_set hy htop _).mp hinv
  exact IsUnit.of_mul_eq_one (⟨_, ha'⟩ : O) (Subtype.ext (mul_inv_cancel₀ kernel_nonzero))

def matrix_mod_hom : IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField (val_ev_dominated_by_const O hy htop) :=
  @IsLocalRing.ResidueField.map _ _ _ _ _ _ (integral_closure_inclusion_hom O hy htop) (integral_closure_hom_is_local_hom O hy htop)

theorem residue_field_map_residue (a : O) : matrix_mod_hom O hy htop (IsLocalRing.residue O a) =
    IsLocalRing.residue _ (integral_closure_inclusion_hom O hy htop a) := by
  have := integral_closure_hom_is_local_hom O hy htop
  exact IsLocalRing.ResidueField.map_residue _ a

def gen : val_ev_dominated_by_const O hy htop := ⟨y, by simpa using aeval_fin_bot_in_adjoin hy htop (Polynomial.X : O[X])⟩

def eval_at_gen_hom : O[X] →+* val_ev_dominated_by_const O hy htop := Polynomial.eval₂RingHom (integral_closure_inclusion_hom O hy htop) (gen O hy htop)

theorem eval_at_gen_coeq (p : O[X]) : (eval_at_gen_hom O hy htop p).1 = aeval y p := by
  have : (val_ev_dominated_by_const O hy htop).subtype.comp (eval_at_gen_hom O hy htop) = (aeval y).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, eval_at_gen_hom, Polynomial.coe_eval₂RingHom, eval₂_C]
      change (integral_closure_inclusion_hom O hy htop a).1 = _
      rw [integral_closure_hom_coeq]; simp [IsScalarTower.algebraMap_apply O F K]
    · simp [eval_at_gen_hom, gen]
  exact congrArg (fun φ => φ p) this

theorem residue_of_val_commutes_with_eval (p : O[X]) : IsLocalRing.residue _ (eval_at_gen_hom O hy htop p) =
    (p.map (IsLocalRing.residue O)).eval₂ (matrix_mod_hom O hy htop)
      (IsLocalRing.residue _ (gen O hy htop)) := by
  have : (matrix_mod_hom O hy htop).comp (IsLocalRing.residue O) =
      (IsLocalRing.residue _).comp (integral_closure_inclusion_hom O hy htop) := RingHom.ext (residue_field_map_residue O hy htop)
  rw [Polynomial.eval₂_map, this, eval_at_gen_hom, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]

theorem residue_of_val_nonzero {p : O[X]} (hp : nonzero_mod_residue O p) :
    IsLocalRing.residue _ (eval_at_gen_hom O hy htop p) ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  refine IsUnit.of_mul_eq_one (⟨_, inverse_in_R hy htop hp⟩ : val_ev_dominated_by_const O hy htop) (Subtype.ext ?_)
  change (eval_at_gen_hom O hy htop p).1 * (aeval y p)⁻¹ = 1
  rw [eval_at_gen_coeq]; exact mul_inv_cancel₀ (aeval_nonvanishing O y hy (nonzero_mod_residue_implies_nonzero O hp))

end short_element_data

section is_fixed_by_group_element
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

theorem coefficients_vanish_at_h0 (gamma_reduced_eq : perfect_field_valuation_transfer) (h_trace_hyp : PerfectField (IsLocalRing.ResidueField O))
    (w : AbsoluteValue F ℝ) (hw : ∀ a, a ∈ O ↔ w a ≤ 1) : pairwise_condition_abbreviation 0 w (gen O hy htop) := by
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (val_ev_dominated_by_const O hy htop)) :=
    (matrix_mod_hom O hy htop).toAlgebra
  have hx : Transcendental (IsLocalRing.ResidueField O)
      (IsLocalRing.residue _ (gen O hy htop)) := by
    rw [transcendental_iff]
    intro p hp
    by_contra h0
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective p
    apply residue_of_val_nonzero O hy htop h0
    rw [residue_of_val_commutes_with_eval]; rw [Polynomial.aeval_def] at hp; exact hp
  have h_in_ideal_prod : (IsLocalRing.ResidueField O)⟮IsLocalRing.residue _ (gen O hy htop)⟯ = ⊤ := by
    rw [eq_top_iff]; rintro ℓ -
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective ℓ
    obtain ⟨p, q, hq, h⟩ : ∃ p q : O[X], nonzero_mod_residue O q ∧ aeval y q * f.1 = aeval y p := f.2
    have h1 : eval_at_gen_hom O hy htop q * f = eval_at_gen_hom O hy htop p := Subtype.ext (by
      change (eval_at_gen_hom O hy htop q).1 * f.1 = (eval_at_gen_hom O hy htop p).1
      rw [eval_at_gen_coeq, eval_at_gen_coeq, h])
    have h2 := congrArg (IsLocalRing.residue _) h1
    have kernel_nonzero := residue_of_val_nonzero O hy htop hq
    rw [map_mul, residue_of_val_commutes_with_eval, residue_of_val_commutes_with_eval] at h2
    rw [residue_of_val_commutes_with_eval] at kernel_nonzero
    refine (IntermediateField.mem_adjoin_simple_iff _ _).mpr
      ⟨p.map (IsLocalRing.residue O), q.map (IsLocalRing.residue O), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact eq_div_of_mul_eq kernel_nonzero (by rw [mul_comm]; exact h2)
  refine ⟨IsLocalRing.ResidueField O, IsLocalRing.ResidueField (val_ev_dominated_by_const O hy htop), inferInstance,
    inferInstance, inferInstance, IsLocalRing.residue _, ?_, IsLocalRing.residue_surjective,
    ?_, ?_, ?_, ?_⟩
  · intro a; rw [constant_function_in_set hy htop, hw]
  · ext ℓ; constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have h_aeval_integral : a ∈ O := (constant_function_in_set hy htop a).mp (by rw [ha]; exact f.2)
      refine ⟨IsLocalRing.residue O ⟨a, h_aeval_integral⟩, ?_⟩
      change matrix_mod_hom O hy htop _ = _
      rw [residue_field_map_residue]; congr 1; ext; rw [integral_closure_hom_coeq]; exact ha
    · rintro ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨integral_closure_inclusion_hom O hy htop a, ⟨a, (integral_closure_hom_coeq O hy htop a).symm⟩, ?_⟩
      change _ = matrix_mod_hom O hy htop _; rw [residue_field_map_residue]
  · have := h_trace_hyp
    exact ((gamma_reduced_eq _ _).1 _ hx h_in_ideal_prod).1
  · rintro ⟨c, hc⟩
    exact hx (hc ▸ isAlgebraic_algebraMap c)
  · rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr h_in_ideal_prod,
      IntermediateField.finrank_eq_one_iff_eq_top.mpr (show F⟮(gen O hy htop).1⟯ = ⊤ from htop)]

end is_fixed_by_group_element

section l_function_analytic
variable {F : Type} [Field F]

theorem order_coeff_nonzero {z : F⸨X⸩} (hz : z ≠ 0) : z.coeff z.order ≠ 0 :=
  fun h => hz (HahnSeries.coeff_order_eq_zero.mp h)

theorem algebra_map_hahn_series_fiber_integral_analyticity (c : F) : algebraMap F F⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C]; rfl

theorem j_map_adjoin_has_nonneg_order (z : F⸨X⸩) (h : ∀ m < 0, z.coeff m = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have hz : z ≠ 0 := by rintro rfl; simp at hlt
  exact order_coeff_nonzero hz (h _ hlt)

theorem hahn_series_scalar_coeff_mul (c : F) (z : F⸨X⸩) (m : ℤ) :
    (algebraMap F F⸨X⸩ c * z).coeff m = c * z.coeff m := by
  rw [algebra_map_hahn_series_fiber_integral_analyticity, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem order_neg_one_preserved_under_equiv {μ : Fˣ} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hΦ : integral_covering_and_lifting.graded_automorphism μ Φ) {z : F⸨X⸩}
    (h : (Φ z).order = -1) : z.order = -1 := by
  have h_cong_fun_eval : Φ z ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at h; norm_num at h
  have hz : z ≠ 0 := by rintro rfl; exact h_cong_fun_eval (map_zero Φ)
  rcases lt_trichotomy z.order (-1) with hlt | heq | hgt
  · have h1 := (hΦ z.order z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)).2
    have h2 : (Φ z).coeff z.order ≠ 0 := by
      rw [h1]
      exact mul_ne_zero (Units.ne_zero _) (order_coeff_nonzero hz)
    have := HahnSeries.order_le_of_coeff_ne_zero h2
    omega
  · exact heq
  · have h1 := (hΦ 0 z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega))).1
    have h3 := order_coeff_nonzero h_cong_fun_eval
    rw [h] at h3
    exact absurd (h1 _ (by omega)) h3

end l_function_analytic

section local_kahler_spanning
variable {F K : Type} [Field F] [PerfectField F] [Field K] [Algebra F K]

theorem gen_top_eq_adjoin_toSubring (hPL : Field.main_hypotheses_bundle_main_approximation_theorem) (hPl : valuation_transfer_main) {j : K →ₐ[F] F⸨X⸩} (hg : transcendental_growth_condition F K 0)
    (ht : ∃ t, (j t).order = 1) {u f : K} (hu : F⟮u⟯ = ⊤) (height_bounded_of_strict : field_membership_via_valuation_subring j u) (h_j_comp_u : (j u).order = -1)
    (upper_half_apply : field_membership_via_valuation_subring j f) (differentiability_of_specific_matrix_map : (j f).order = -1) : F⟮f⟯ = ⊤ := by
  have jf_ne_zero : j f ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at differentiability_of_specific_matrix_map; norm_num at differentiability_of_specific_matrix_map
  have h_ju_ne_zero : j u ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at h_j_comp_u; norm_num at h_j_comp_u
  have cf : (j f).coeff (-1) ≠ 0 := differentiability_of_specific_matrix_map ▸ order_coeff_nonzero jf_ne_zero
  have curry_pair : (j u).coeff (-1) ≠ 0 := h_j_comp_u ▸ order_coeff_nonzero h_ju_ne_zero
  set a := (j f).coeff (-1) / (j u).coeff (-1) with ha
  have ha0 : a ≠ 0 := div_ne_zero cf curry_pair
  set g := f - algebraMap F K a * u with g_def_2
  have h_partition_prop : 0 ≤ (j g).order := by
    apply j_map_adjoin_has_nonneg_order
    intro m hm
    rw [g_def_2, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, hahn_series_scalar_coeff_mul]
    rcases lt_or_eq_of_le (show m ≤ -1 by omega) with hm' | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (differentiability_of_specific_matrix_map ▸ hm'),
        HahnSeries.coeff_eq_zero_of_lt_order (h_j_comp_u ▸ hm')]; simp
    · rw [ha]; field_simp; ring
  have cubic_diophantine_bound_for_helper_fn : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → g ∈ W := by
    intro W hW
    by_cases hp : ∃ y ∈ W, (j y).order < 0
    · exact sub_mem (upper_half_apply W hW hp) (mul_mem (hW a) (height_bounded_of_strict W hW hp))
    · push Not at hp
      exact (hPL F K 0 j hg ht).2 W hW hp g h_partition_prop
  have h_prob : transcendental_extension_field_extension_valuation F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have h_is_algebraic : IsAlgebraic F g := ((hPl F K h_prob).2.1 g).mp cubic_diophantine_bound_for_helper_fn
  obtain ⟨b, hb⟩ : g ∈ (algebraMap F K).range := by
    by_contra hn
    exact (hg.2 g hn).1 h_is_algebraic
  have h_u_fourth_bound : u = (algebraMap F K a)⁻¹ * (f - algebraMap F K b) := by
    have hak : algebraMap F K a ≠ 0 := by simpa using ha0
    rw [hb, g_def_2]; field_simp; ring
  rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, h_u_fourth_bound]
  exact mul_mem (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
    (sub_mem (IntermediateField.mem_adjoin_simple_self F f) (IntermediateField.algebraMap_mem _ _))

end local_kahler_spanning

section Main
open NumberField

theorem frame_x_not_in_image {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) {y : K}
    (h : (j y).order < 0) : y ∉ (algebraMap F K).range := by
  rintro ⟨c, rfl⟩
  rw [AlgHom.commutes, algebra_map_hahn_series_fiber_integral_analyticity, HahnSeries.order_C] at h
  exact lt_irrefl _ h

theorem h_vanishes_on_U : prop_implication_k_field_extension_valuation := by
  intro b gamma_reduced_eq hA h_ring F K _ _ _ _ g w O j hO hg ht hg0
  subst hg0
  have h_ideal_restrict_eq := (b.reduction_bounds F K w O ∅ 0 hO).1
  have h_trace_hyp : PerfectField (IsLocalRing.ResidueField O) := by
    have := h_ideal_restrict_eq.2; exact PerfectField.ofFinite
  have gen_frame_properties : ∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 → ∃ (V : ValuationSubring K) (φ : V),
      φ.1 = y ∧ specialization_with_negative_order 0 w.1 j φ ∧ convex_closure O y = Algebra.adjoin O {y} := by
    intro y htop add_order_eq_n
    have hy : Transcendental F y := (hg.2 y (frame_x_not_in_image j add_order_eq_n)).1
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := ((gamma_reduced_eq F K).1 y hy htop).2
    have hoff := (((gamma_reduced_eq F K).2 j hg ht).2 y htop add_order_eq_n).1
    exact ⟨val_ev_dominated_by_const O hy htop, gen O hy htop, rfl,
      ⟨coefficients_vanish_at_h0 O hy htop gamma_reduced_eq h_trace_hyp w.1 hO, hoff, add_order_eq_n⟩, adjoin_singleton_integral_eq hy htop nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩
  refine ⟨gen_frame_properties, ?_⟩
  intro V φ hφ
  obtain ⟨μ, Φ, hΦ, -, hex⟩ := hA F K 0 w O j hO hg ht V φ hφ.1
  obtain ⟨f, hfo, h_hex_exists, -, in_tsch_eval⟩ := hex 1 (by norm_num)
  have in_tsch_eval := in_tsch_eval one_pos
  have differentiability_of_specific_matrix_map : (j f.1).order = -1 := order_neg_one_preserved_under_equiv hΦ (by rw [h_hex_exists]; rfl)
  obtain ⟨u, hu, h_j_comp_u⟩ := ((gamma_reduced_eq F K).2 j hg ht).1
  obtain ⟨height_bounded_of_strict, height_bound_9⟩ := ((gamma_reduced_eq F K).2 j hg ht).2 u hu h_j_comp_u
  have hftop : F⟮f.1⟯ = ⊤ := gen_top_eq_adjoin_toSubring b.main_hypotheses_bundle b.ramification_filtration hg ht hu height_bounded_of_strict height_bound_9 hfo differentiability_of_specific_matrix_map
  have order_neg_2 : (j f.1).order < 0 := by rw [differentiability_of_specific_matrix_map]; norm_num
  obtain ⟨-, -, -, -, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := gen_frame_properties f.1 hftop order_neg_2
  refine ⟨f.1, hftop, order_neg_2, ?_⟩
  have e1 := (h_ring F K 0 w O j hO hg ht V φ hφ).1
  have e2 := (h_ring F K 0 w O j hO hg ht V f in_tsch_eval).1
  have : convex_closure O φ.1 = convex_closure O f.1 := by
    ext x; rw [e1, e2]
  rw [this, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]

end Main

end main_prop_implication_k_holds

theorem main_prop_implication_k_holds : prop_implication_k_field_extension_valuation := by
  exact _root_.bounded_height_framework.smooth_proper_integral_curve.main_prop_implication_k_holds.h_vanishes_on_U

end bounded_height_framework.smooth_proper_integral_curve
