import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace main_theorem_19

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
  [Algebra Ω F] [Algebra F K]

variable (L Ω F) in
def P (D : lattice_integral_closure K) : Prop :=
  ∃ (l : List F) (R : Finset F), list_not_in_image Ω l ∧ finset_nontrivial R ∧ equivalent_characters L Ω (list_norm_sum K l) (D + norm_of_finset K R)

theorem union_preserves_finset_nontrivial {S T : Finset F} (h : finset_nontrivial S) : finset_nontrivial (S ∪ T) :=
  let ⟨s, hs, h0⟩ := h
  ⟨s, Finset.mem_union_left _ hs, h0⟩

theorem max_product_identity_ordered {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (h1 : a ≤ b)
    (h2 : b ≤ c) :
    max (max a b) c * max (max (a * b) (b * c)) (c * a) = max a b * max b c * max c a := by
  have e1 : max a b = b := max_eq_right h1
  have e2 : max b c = c := max_eq_right h2
  have eval_one_neg_three_sum_twelve : max c a = c := max_eq_left (h1.trans h2)
  have eval_one_plus_three_sum_twelve : max (a * b) (b * c) = b * c :=
    max_eq_right (by rw [mul_comm b c]; exact mul_le_mul_left (h1.trans h2) b)
  have eval_zero_neg_poly_eq_t_minus_three_sq : max (b * c) (c * a) = b * c :=
    max_eq_left (by rw [mul_comm b c]; exact mul_le_mul_right h1 c)
  rw [e1, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, eval_zero_neg_poly_eq_t_minus_three_sq]
  exact mul_comm _ _

theorem triangular_map {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x y z : Γ) :
    max (max x y) z * max (max (x * y) (y * z)) (z * x) = max x y * max y z * max z x := by
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | exact max_product_identity_ordered (a := x) (b := y) (c := z) (by assumption) (by assumption)
    | (have h := max_product_identity_ordered (a := x) (b := z) (c := y) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := max_product_identity_ordered (a := y) (b := x) (c := z) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := max_product_identity_ordered (a := y) (b := z) (c := x) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := max_product_identity_ordered (a := z) (b := x) (c := y) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := max_product_identity_ordered (a := z) (b := y) (c := x) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)

theorem valuation_max_sub_one_eq_max_one (V : ValuationSubring K) (X Y : K) (e : Y = X - 1) :
    max (V.valuation X) (V.valuation Y) = max 1 (V.valuation X) := by
  subst e
  apply le_antisymm
  · refine max_le (le_max_right _ _) ?_
    have := V.valuation.map_sub X 1
    rw [map_one] at this
    exact this.trans (max_comm _ _).le
  · refine max_le ?_ (le_max_left _ _)
    have := V.valuation.map_sub X (X - 1)
    rwa [sub_sub_cancel, map_one] at this

theorem valuation_max_one_sub_one_eq_max_one (V : ValuationSubring K) (X Y : K) (e : Y = X - 1) :
    max 1 (V.valuation Y) = max 1 (V.valuation X) := by
  subst e
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    have := V.valuation.map_sub X 1
    rw [map_one] at this
    exact this.trans (max_comm _ _).le
  · refine max_le (le_max_left _ _) ?_
    have := V.valuation.map_add (X - 1) 1
    rw [sub_add_cancel, map_one] at this
    exact this.trans (max_comm _ _).le

section Closed

variable [IsAlgClosed K]

theorem P.congr {D D' : lattice_integral_closure K} (h : P L Ω F D) (e : equivalent_characters L Ω D D') : P L Ω F D' := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  exact ⟨l, R, hl, hR, fun V hV => by rw [hs V hV, S_bound_add_le_shift, S_bound_add_le_shift, e V hV]⟩

theorem P.add {D D' : lattice_integral_closure K} (h : P L Ω F D) (h' : P L Ω F D') : P L Ω F (D + D') := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  obtain ⟨l', R', hl', hR', hs'⟩ := h'
  refine ⟨l ++ l', R * R', fun u hu => ?_, hR.mul hR', fun V hV => ?_⟩
  · rcases List.mem_append.mp hu with hu | hu
    exacts [hl u hu, hl' u hu]
  · rw [valuation_list_append, S_bound_add_le_shift, hs V hV, hs' V hV, S_bound_add_le_shift, S_bound_add_le_shift, S_bound_add_le_shift, S_bound_add_le_shift,
      valuation_of_integral_closure_mul hR hR']
    exact mul_mul_mul_comm _ _ _ _

theorem P.bound_x_minus_y {D : lattice_integral_closure K} {S : Finset F} (hS : finset_nontrivial S) (h : P L Ω F (D + norm_of_finset K S)) :
    P L Ω F D := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  refine ⟨l, S * R, hl, hS.mul hR, fun V hV => ?_⟩
  rw [hs V hV, S_bound_add_le_shift, S_bound_add_le_shift, S_bound_add_le_shift, valuation_of_integral_closure_mul hS hR, mul_assoc]

theorem P.zero_2 : P L Ω F (0 : lattice_integral_closure K) :=
  ⟨[], 1, fun u hu => by simp at hu, finset_one_satisfies_predicate, fun V _ => by
    rw [valuation_list_nil_zero, zero_add, divisor_valuation_zero, valuation_of_integral_closure_trivial]⟩

theorem P.P_pair_one_u {u : F} (hu : list_not_in_image Ω [u]) : P L Ω F (norm_of_finset K {1, u}) :=
  ⟨[u], 1, hu, finset_one_satisfies_predicate, fun V _ => by
    rw [valuation_list_cons, valuation_list_nil_zero, add_zero, S_bound_add_le_shift, valuation_of_integral_closure_trivial, mul_one]⟩

theorem P.mk_val_x {a : F} (ha : a ≠ 0) : P L Ω F (norm_of_finset K {a}) :=
  ⟨[], {a⁻¹}, fun u hu => by simp at hu, ⟨a⁻¹, by simp, inv_ne_zero ha⟩, fun V _ => by
    rw [valuation_list_nil_zero, divisor_valuation_zero, S_bound_add_le_shift, valuation_of_integral_closure_eq_sup (S := {a}) ⟨a, by simp, ha⟩,
      valuation_of_integral_closure_eq_sup (S := {a⁻¹}) ⟨a⁻¹, by simp, inv_ne_zero ha⟩]
    simp [map_inv₀, ha]⟩

theorem valuation_union_max {S T : Finset F} (h : finset_nontrivial S) (h' : finset_nontrivial T) (V : ValuationSubring K) :
    weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K (S ∪ T)) V = max (weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K S) V) (weight_function_sieve_bilinear_intersection_axioms (norm_of_finset K T) V) := by
  rw [valuation_of_integral_closure_eq_sup (union_preserves_finset_nontrivial h), valuation_of_integral_closure_eq_sup h, valuation_of_integral_closure_eq_sup h', Finset.sup_union]

theorem divisor_pair_decomposition {a b : F} (ha : a ≠ 0) :
    equivalent_characters L Ω (norm_of_finset K {a, b}) (norm_of_finset K {a} + norm_of_finset K {1, b / a}) := fun V _ => by
  have frame_derivative_formula : V.valuation (algebraMap F K a) ≠ 0 := by simp [ha]
  rw [S_bound_add_le_shift, valuation_of_integral_closure_pair, valuation_of_integral_closure_eq_sup (S := {a, b}) ⟨a, by simp, ha⟩, valuation_of_integral_closure_eq_sup (S := {a}) ⟨a, by simp, ha⟩]
  simp only [Finset.sup_insert, Finset.sup_singleton, map_div₀]
  rw [mul_max, mul_one, mul_div_cancel₀ _ frame_derivative_formula]

theorem divisor_triple_union_decomposition {A B C : Finset F} (hA : finset_nontrivial A) (hB : finset_nontrivial B) (hC : finset_nontrivial C) :
    equivalent_characters L Ω (norm_of_finset K (A ∪ B ∪ C) + norm_of_finset K (A * B ∪ B * C ∪ C * A))
      (norm_of_finset K (A ∪ B) + norm_of_finset K (B ∪ C) + norm_of_finset K (C ∪ A)) := fun V _ => by
  rw [S_bound_add_le_shift, S_bound_add_le_shift, S_bound_add_le_shift, valuation_union_max (union_preserves_finset_nontrivial hA) hC, valuation_union_max hA hB,
    valuation_union_max (union_preserves_finset_nontrivial (hA.mul hB)) (hC.mul hA), valuation_union_max (hA.mul hB) (hB.mul hC),
    valuation_union_max hB hC, valuation_union_max hC hA, valuation_of_integral_closure_mul hA hB, valuation_of_integral_closure_mul hB hC, valuation_of_integral_closure_mul hC hA]
  exact triangular_map _ _ _

theorem Q : ∀ T : Finset F, 0 ∉ T → T.Nonempty →
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → P L Ω F (norm_of_finset K {1, b / a})) → P L Ω F (norm_of_finset K T) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro h0 kernel_nonzero H
  have sub : ∀ S ⊂ T, S.Nonempty → P L Ω F (norm_of_finset K S) := fun S hS hSn =>
    ih S hS (fun h => h0 (hS.subset h)) hSn
      (fun a ha b hb hab => H a (hS.subset ha) b (hS.subset hb) hab)
  obtain ⟨a, ha⟩ := kernel_nonzero
  have ha0 : a ≠ 0 := fun e => h0 (e ▸ ha)
  by_cases h1 : T.erase a = ∅
  · have hT : T = {a} := by
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        by_contra hza
        have : z ∈ T.erase a := Finset.mem_erase.mpr ⟨hza, hz⟩
        rw [h1] at this
        simp at this
      · rintro rfl
        exact ha
    rw [hT]
    exact P.mk_val_x ha0
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h1
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have h_ball_bound_2 : b ∈ T := Finset.mem_of_mem_erase hb
  have corollary_Q : b ≠ 0 := fun e => h0 (e ▸ h_ball_bound_2)
  by_cases h2 : (T.erase a).erase b = ∅
  · have hT : T = {a, b} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_contra hz'
        push Not at hz'
        have : z ∈ (T.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hz'.2, Finset.mem_erase.mpr ⟨hz'.1, hz⟩⟩
        rw [h2] at this
        simp at this
      · rintro (rfl | rfl)
        exacts [ha, h_ball_bound_2]
    rw [hT]
    exact ((P.mk_val_x ha0).add (H a ha b h_ball_bound_2 hba.symm)).congr
      fun V hV => (divisor_pair_decomposition ha0 V hV).symm
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h2
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
  have h_case : c ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  set C := (T.erase a).erase b with hC
  have hsub : C ⊆ T := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  have hT : T = {a} ∪ {b} ∪ C := by
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton, hC, Finset.mem_erase]
    constructor
    · intro hz
      by_cases hza : z = a
      · exact Or.inl (Or.inl hza)
      by_cases hzb : z = b
      · exact Or.inl (Or.inr hzb)
      exact Or.inr ⟨hzb, hza, hz⟩
    · rintro ((rfl | rfl) | ⟨-, -, hz⟩)
      exacts [ha, h_ball_bound_2, hz]
  have norm_sup : finset_nontrivial ({a} : Finset F) := ⟨a, by simp, ha0⟩
  have exponential_growth_bounds_4 : finset_nontrivial ({b} : Finset F) := ⟨b, by simp, corollary_Q⟩
  have indexed_case : finset_nontrivial C := ⟨c, hc, fun e => h0 (e ▸ h_case)⟩
  have s1 : {a} ∪ {b} ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨c, h_case, ?_⟩
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [ha, h_ball_bound_2]
    · simp [hca, hcb]
  have s2 : {b} ∪ C ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨a, ha, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · rw [Finset.mem_singleton.mp hz]; exact h_ball_bound_2
      · exact hsub hz
    · simp [hC, hba.symm]
  have main_theorem_chain_2_main_implication_chains : C ∪ {a} ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨b, h_ball_bound_2, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hsub hz
      · rw [Finset.mem_singleton.mp hz]; exact ha
    · simp [hC, hba]
  have valuation_subring_matrix_transfer := sub _ s1 ⟨a, by simp⟩
  have lie_adjoint_and_bilinear_forms := sub _ s2 ⟨b, by simp⟩
  have gaussian_sum_period_domain := sub _ main_theorem_chain_2_main_implication_chains ⟨a, by simp⟩
  have e := divisor_triple_union_decomposition (K := K) (L := L) (Ω := Ω) norm_sup exponential_growth_bounds_4 indexed_case
  rw [← hT] at e
  exact P.bound_x_minus_y (union_preserves_finset_nontrivial (union_preserves_finset_nontrivial (norm_sup.mul exponential_growth_bounds_4))) (((valuation_subring_matrix_transfer.add lie_adjoint_and_bilinear_forms).add gaussian_sum_period_domain).congr
    fun V hV => (e V hV).symm)

end Closed

section step_function_structure_matrix_step_filtration_foundations

variable {y : F}

theorem linear_form_nonzero (hy : list_not_in_image Ω [y]) {α β : Ω} (hα : α ≠ 0) :
    algebraMap Ω F α * y + algebraMap Ω F β ≠ 0 := by
  intro h
  have hα' : algebraMap Ω F α ≠ 0 := (map_ne_zero _).mpr hα
  apply hy y (List.mem_singleton_self y) (-β / α)
  rw [map_div₀, map_neg, eq_div_iff hα']
  linear_combination h

theorem F_gl_action_compat (hy : list_not_in_image Ω [y]) {α β γ δ : Ω} (hα : α ≠ 0) (hd : α * δ - β * γ ≠ 0) :
    list_not_in_image Ω [(algebraMap Ω F γ * y + algebraMap Ω F δ) /
      (algebraMap Ω F α * y + algebraMap Ω F β)] := by
  intro w hw c hc
  rw [List.mem_singleton.mp hw, div_eq_iff (linear_form_nonzero hy hα)] at hc
  by_cases h : γ - c * α = 0
  · have hγ : algebraMap Ω F γ - algebraMap Ω F c * algebraMap Ω F α = 0 := by
      rw [← map_mul, ← map_sub, h, map_zero]
    have h2 : algebraMap Ω F (δ - c * β) = 0 := by
      rw [map_sub, map_mul]
      linear_combination hc - y * hγ
    have h3 : δ - c * β = 0 := (map_eq_zero_iff _ (algebraMap Ω F).injective).mp h2
    exact hd (by linear_combination α * h3 - β * h)
  · have kernel_nonzero : algebraMap Ω F γ - algebraMap Ω F c * algebraMap Ω F α ≠ 0 := by
      rw [← map_mul, ← map_sub]; exact (map_ne_zero _).mpr h
    apply hy y (List.mem_singleton_self y) ((c * β - δ) / (γ - c * α))
    rw [map_div₀, map_sub, map_sub, map_mul, map_mul, eq_div_iff kernel_nonzero]
    linear_combination hc

def S (c : Ω) : Finset (Ω × Ω) := {(1, 0), (1, -1), (c, -(2 * c)), (c, -(3 * c))}

def r (y : F) (p : Ω × Ω) : F := algebraMap Ω F p.1 * y + algebraMap Ω F p.2

theorem nonzero_first_component_in_S {c : Ω} (hc : c ≠ 0) : ∀ p ∈ S c, p.1 ≠ 0 := by
  intro p hp
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [hc]

theorem distinct_elements_determinant_nonzero [CharZero Ω] {c : Ω} (hc : c ≠ 0) :
    ∀ p ∈ S c, ∀ q ∈ S c, p ≠ q → p.1 * q.2 - p.2 * q.1 ≠ 0 := by
  intro p hp q hq hpq
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | (intro h; ring_nf at h; simp_all)

theorem mem_T_iff_coeff_in_R {c : Ω} {a : F}
    (ha : a ∈ ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F)) :
    ∃ p ∈ S c, a = r y p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨(1, 0), by simp [S], by simp [r]⟩
  · exact ⟨(1, -1), by simp [S], by simp [r, sub_eq_add_neg]⟩
  · exact ⟨(c, -(2 * c)), by simp [S], by
    simp only [r, map_mul, map_neg, map_ofNat]; ring⟩
  · exact ⟨(c, -(3 * c)), by simp [S], by
    simp only [r, map_mul, map_neg, map_ofNat]; ring⟩

variable [IsAlgClosed K]

theorem degree_bound_for_specific_set {c : Ω}
    (hN : finset_nontrivial ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F)) :
    equivalent_characters L Ω (norm_of_finset K ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F))
      (norm_of_finset K {1, algebraMap Ω F c} + norm_of_finset K {1, y}) := fun V _ => by
  rw [S_bound_add_le_shift, valuation_of_integral_closure_pair, valuation_of_integral_closure_pair, valuation_of_integral_closure_eq_sup hN]
  simp only [Finset.sup_insert, Finset.sup_singleton, map_mul, map_sub, map_one, map_ofNat]
  set X := algebraMap F K y
  have hB : max (V.valuation (X - 2)) (V.valuation (X - 3)) = max 1 (V.valuation X) := by
    rw [valuation_max_sub_one_eq_max_one V (X - 2) (X - 3) (by ring), valuation_max_one_sub_one_eq_max_one V (X - 1) (X - 2) (by ring),
      valuation_max_one_sub_one_eq_max_one V X (X - 1) rfl]
  rw [← max_assoc, valuation_max_sub_one_eq_max_one V X (X - 1) rfl, ← mul_max, hB, max_mul, one_mul]

theorem property_P_for_principal_elements [CharZero Ω] (hy : list_not_in_image Ω [y]) (u : F) : P L Ω F (norm_of_finset K {1, u}) := by
  by_cases hu : list_not_in_image Ω [u]
  · exact P.P_pair_one_u hu
  obtain ⟨c, rfl⟩ : ∃ c : Ω, u = algebraMap Ω F c := by
    by_contra hc
    push Not at hc
    exact hu fun w hw c => by rw [List.mem_singleton.mp hw]; exact hc c
  by_cases hc : c = 0
  · subst hc
    refine P.zero_2.congr fun V _ => ?_
    rw [divisor_valuation_zero, valuation_of_integral_closure_pair]
    simp
  have h0 : (0 : F) ∉
      ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F) :=
    fun h => by
      obtain ⟨p, hp, e⟩ := mem_T_iff_coeff_in_R h
      exact linear_form_nonzero hy (nonzero_first_component_in_S hc p hp) e.symm
  have hN : finset_nontrivial ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F) :=
    ⟨y, by simp, fun e => h0 (by rw [← e]; simp)⟩
  have hQ := Q (L := L) (K := K) _ h0 ⟨y, by simp⟩ fun a ha b hb hab => by
    obtain ⟨p, hp, rfl⟩ := mem_T_iff_coeff_in_R ha
    obtain ⟨q, hq, rfl⟩ := mem_T_iff_coeff_in_R hb
    have hpq : p ≠ q := fun e => hab (e ▸ rfl)
    exact P.P_pair_one_u (F_gl_action_compat hy (nonzero_first_component_in_S hc p hp) (distinct_elements_determinant_nonzero hc p hp q hq hpq))
  exact P.bound_x_minus_y (finset_pair_satisfies_predicate y) (hQ.congr (degree_bound_for_specific_set hN))

theorem degree_bound_erase_zero {T : Finset F} (hT : finset_nontrivial T) : equivalent_characters L Ω (norm_of_finset K (T.erase 0)) (norm_of_finset K T) :=
  fun V _ => by
  obtain ⟨s, hs, h0⟩ := hT
  rw [valuation_of_integral_closure_eq_sup (S := T.erase 0) ⟨s, Finset.mem_erase.mpr ⟨h0, hs⟩, h0⟩, valuation_of_integral_closure_eq_sup (S := T) ⟨s, hs, h0⟩]
  apply le_antisymm (Finset.sup_mono (Finset.erase_subset _ _))
  refine Finset.sup_le fun z hz => ?_
  by_cases norm_nonneg_z : z = 0
  · simp [norm_nonneg_z]
  · exact Finset.le_sup (f := fun s => V.valuation (algebraMap F K s))
      (Finset.mem_erase.mpr ⟨norm_nonneg_z, hz⟩)

end step_function_structure_matrix_step_filtration_foundations

end main_theorem_19

theorem main_theorem_19 : field_element_factorization_alias := by
  unfold field_element_factorization_alias field_element_factorization_property universal_quantifier_wrapper_scheme_height_bounds
  intro L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ y hy T hT
  have := hx.closed
  have : CharZero L := hL.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have hm : list_not_in_image Ω [y] := algebraic_over_omega hx hy
  have kernel_nonzero : (T.erase 0).Nonempty :=
    let ⟨s, hs, h0⟩ := hT
    ⟨s, Finset.mem_erase.mpr ⟨h0, hs⟩⟩
  have hQ := main_theorem_19.Q (L := L) (Ω := Ω) (K := K) (T.erase 0) (by simp) kernel_nonzero
    fun a _ b _ _ => main_theorem_19.property_P_for_principal_elements hm (b / a)
  obtain ⟨l, R, hl, hR, hs⟩ := hQ.congr (main_theorem_19.degree_bound_erase_zero hT)
  exact ⟨l, R, hl, hR, hs⟩

end bounded_height_framework.scheme_height_bounds.integral_element_structure
