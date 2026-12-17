import Proofs.kaehler_rank_formula

noncomputable section

namespace bounded_height_framework.valuation_derivation_framework

open Classical bounded_height_framework.derivation_valuation_complex Polynomial IntermediateField Module

namespace ordered_group_valuation_lemmas

def mk (a : ℝ) (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def E (x : Γ) (s : ℝ) : ℝ := log_cubed_bound x + valuation_int_part x * s

lemma mk_nonzero (a : ℝ) (n : ℤ) : mk a n ≠ 0 := WithZero.coe_ne_zero

lemma real_part_mk (a : ℝ) (n : ℤ) : log_cubed_bound (mk a n) = a := by
  simp [log_cubed_bound, mk]

lemma int_part_mk (a : ℝ) (n : ℤ) : valuation_int_part (mk a n) = n := by
  simp [valuation_int_part, mk]

lemma eq_mk_of_ne_zero {x : Γ} (hx : x ≠ 0) : x = mk (log_cubed_bound x) (valuation_int_part x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [log_cubed_bound, valuation_int_part, mk, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  congr 1

lemma gamma_mk_mul_gamma_ordered_group_construction (a b : ℝ) (n m : ℤ) : mk a n * mk b m = mk (a + b) (n + m) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rfl

lemma mk_le_mk_iff_gamma_order_cross_ratio {a b : ℝ} {n m : ℤ} : mk a n ≤ mk b m ↔ a < b ∨ (a = b ∧ m ≤ n) := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex,
    neg_le_neg_iff]

lemma mk_lt_mk_iff_gamma_order_cross_ratio {a b : ℝ} {n m : ℤ} : mk a n < mk b m ↔ a < b ∨ (a = b ∧ m < n) := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex,
    neg_lt_neg_iff]

lemma gamma_one_eq_mk_zero_zero : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl


lemma first_component_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy, gamma_mk_mul_gamma_ordered_group_construction, real_part_mk, real_part_mk, real_part_mk]

lemma second_component_multiplicative {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy, gamma_mk_mul_gamma_ordered_group_construction, int_part_mk, int_part_mk, int_part_mk]

lemma E_mul {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) : E (x * y) s = E x s + E y s := by
  simp only [E, first_component_multiplicative hx hy, second_component_multiplicative hx hy]; push_cast; ring

lemma inv_mk_2 (a : ℝ) (n : ℤ) : (mk a n)⁻¹ = mk (-a) (-n) := by
  rw [inv_eq_of_mul_eq_one_right]; rw [gamma_mk_mul_gamma_ordered_group_construction, gamma_one_eq_mk_zero_zero]; simp

lemma E_inv {x : Γ} (hx : x ≠ 0) (s : ℝ) : E x⁻¹ s = - E x s := by
  rw [eq_mk_of_ne_zero hx, inv_mk_2]; simp only [E, real_part_mk, int_part_mk]; push_cast; ring

lemma le_of_snd_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : valuation_int_part x = valuation_int_part y) : x ≤ y ↔ log_cubed_bound x ≤ log_cubed_bound y := by
  rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy, mk_le_mk_iff_gamma_order_cross_ratio, real_part_mk, real_part_mk, h]
  constructor
  · rintro (h | ⟨h, -⟩) <;> linarith
  · intro h'; rcases h'.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩

lemma order_anti_isomorphism_lt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : valuation_int_part x = valuation_int_part y) : x < y ↔ log_cubed_bound x < log_cubed_bound y := by
  rw [← not_le, ← not_le, le_of_snd_eq hy hx h.symm]

lemma order_anti_isomorphism_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : valuation_int_part x = valuation_int_part y) : x = y ↔ log_cubed_bound x = log_cubed_bound y := by
  constructor
  · rintro rfl; rfl
  · intro h'; rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy, h, h']

lemma eventually_E_lt_near_zero {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0), E x s < E y s := by
  rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy, mk_lt_mk_iff_gamma_order_cross_ratio] at h
  rcases h with h | ⟨h1, h2⟩
  · have hc : Filter.Tendsto (fun s : ℝ => (log_cubed_bound y - log_cubed_bound x) + ((valuation_int_part y : ℝ) - valuation_int_part x) * s)
        (nhds 0) (nhds ((log_cubed_bound y - log_cubed_bound x) + ((valuation_int_part y : ℝ) - valuation_int_part x) * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    have := hc.eventually_const_lt
      (show (0 : ℝ) < log_cubed_bound y - log_cubed_bound x + ((valuation_int_part y : ℝ) - valuation_int_part x) * 0 by simp; linarith)
    filter_upwards [nhdsWithin_le_nhds this] with s hs
    simp only [E]; linarith
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simp only [E, h1]
    have : ((valuation_int_part x : ℝ) - valuation_int_part y) * s < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast sub_pos.mpr h2) hs
    nlinarith

lemma component_inv {x : Γ} (hx : x ≠ 0) : log_cubed_bound x⁻¹ = - log_cubed_bound x := by
  rw [eq_mk_of_ne_zero hx, inv_mk_2, real_part_mk, real_part_mk]

lemma log_valuation_inv {x : Γ} (hx : x ≠ 0) : valuation_int_part x⁻¹ = - valuation_int_part x := by
  rw [eq_mk_of_ne_zero hx, inv_mk_2, int_part_mk, int_part_mk]

lemma residue_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero => rw [pow_zero, gamma_one_eq_mk_zero_zero, int_part_mk]; simp
  | succ n ih => rw [pow_succ, second_component_multiplicative (pow_ne_zero _ hx) hx, ih]; push_cast; ring

def Val {p : ℕ} [Fact p.Prime] (γ : Γ) : Prop :=
  ∃ t : PadicAlgCl p, t ≠ 0 ∧ log_cubed_bound γ = Real.log ‖t‖

section
variable {p : ℕ} [Fact p.Prime]

lemma val_mk_log_norm {t : PadicAlgCl p} (ht : t ≠ 0) : Val (p := p) (mk (Real.log ‖t‖) 0) :=
  ⟨t, ht, real_part_mk _ _⟩

lemma val_maps_to_zero : Val (p := p) 1 := ⟨1, one_ne_zero, by rw [gamma_one_eq_mk_zero_zero, real_part_mk]; simp⟩

lemma val_mul_on_sub {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : Val (p := p) x) (h2 : Val (p := p) y) :
    Val (p := p) (x * y) := by
  obtain ⟨t, ht, e⟩ := h1
  obtain ⟨t', ht', e'⟩ := h2
  refine ⟨t * t', mul_ne_zero ht ht', ?_⟩
  rw [first_component_multiplicative hx hy, e, e', norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr ht')]

lemma val_inv_ordered_group_valuation_lemmas {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) : Val (p := p) x⁻¹ := by
  obtain ⟨t, ht, e⟩ := h1
  exact ⟨t⁻¹, inv_ne_zero ht, by rw [component_inv hx, e, norm_inv, Real.log_inv]⟩

lemma valuation_preserves_power {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) (n : ℕ) : Val (p := p) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact val_maps_to_zero
  | succ n ih => rw [pow_succ]; exact val_mul_on_sub (pow_ne_zero _ hx) hx ih h1

lemma val_finset_sup (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → Γ) (h : ∀ n ∈ s, Val (p := p) (f n)) :
    Val (p := p) (s.sup f) := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup s hs f
  rw [e]; exact h i hi

end

section
variable {p : ℕ} [Fact p.Prime]

lemma norm_p_pos_ordered_group_valuation_lemmas : 0 < ‖(p : PadicAlgCl p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

lemma norm_p_lt_one_ordered_group_valuation_lemmas : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [one_div, NNReal.coe_inv, NNReal.coe_natCast]
  exact inv_lt_one_of_one_lt₀ h1

lemma exists_norm_between_zero_one (r : ℝ) (hr : r < 1) :
    ∃ σ : PadicAlgCl p, r < ‖σ‖ ∧ ‖σ‖ < 1 := by
  rcases le_or_gt r 0 with h0 | h0
  · exact ⟨p, lt_of_le_of_lt h0 norm_p_pos_ordered_group_valuation_lemmas, norm_p_lt_one_ordered_group_valuation_lemmas⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_p_pos_ordered_group_valuation_lemmas (p := p)) hr
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rintro rfl; simp at hN; linarith [norm_p_lt_one_ordered_group_valuation_lemmas (p := p)]
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero valuation_bound_submodule_2)
  have hn : ‖σ‖ ^ N = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hσ]
  refine ⟨σ, ?_, ?_⟩
  · by_contra h
    rw [not_lt] at h
    have := pow_le_pow_left₀ (norm_nonneg σ) h N
    linarith
  · by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := N) h
    linarith [norm_p_lt_one_ordered_group_valuation_lemmas (p := p)]

variable (p) in
def step_function_structure_entropy_decomposition_determinant : Filter (PadicAlgCl p) := Filter.comap (fun σ => ‖σ‖) (nhdsWithin 1 (Set.Iio 1))

instance : (step_function_structure_entropy_decomposition_determinant p).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨r, hr, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨σ, h1, h2⟩ := exists_norm_between_zero_one (p := p) r hr
  exact ⟨σ, hsub ⟨h1, h2⟩⟩

lemma eventually_norm_between {c : PadicAlgCl p} (hc : ‖c‖ < 1) : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, ‖c‖ < ‖σ‖ ∧ ‖σ‖ < 1 :=
  Filter.Eventually.comap (Ioo_mem_nhdsLT hc) _

lemma log_norm_tendsto_zero : Filter.Tendsto (fun σ : PadicAlgCl p => Real.log ‖σ‖) (step_function_structure_entropy_decomposition_determinant p)
    (nhdsWithin 0 (Set.Iio 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at h
    exact h.comp (Filter.tendsto_comap.mono_right nhdsWithin_le_nhds)
  · filter_upwards [eventually_norm_between (c := (0 : PadicAlgCl p)) (by simp)] with σ hσ
    simp only [norm_zero] at hσ
    exact Real.log_neg hσ.1 hσ.2

lemma eventually_implies_uniform (P : PadicAlgCl p → Prop) (h : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, P σ) :
    ∃ r < 1, ∀ σ, r < ‖σ‖ → ‖σ‖ < 1 → P σ := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp h
  obtain ⟨r, hr, h_support_subset⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  exact ⟨r, hr, fun σ h1 h2 => hsub (h_support_subset ⟨h1, h2⟩)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}

local notation "ι" => algebraMap (PadicAlgCl p) F

def max_distance (b : Bool) (c σ : PadicAlgCl p) : PadicAlgCl p := if b then σ else c / σ

def flat_case_split (H : valuation_family_structure D z c) (b : Bool) (σ : PadicAlgCl p) : Valuation F Γ := H.v 0 (max_distance b c σ)

def gamma_from_bool (b : Bool) (c : PadicAlgCl p) : Γ := if b then mk 0 1 else mk (Real.log ‖c‖) (-1)

lemma bool_select_satisfies_condition {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖)
    (h2 : ‖σ‖ < 1) : good_sequence_properties c 0 (max_distance b c σ) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
  · cases b
    · exact div_ne_zero (hb rfl) hσ
    · exact hσ
  · cases b
    · simp only [max_distance, Bool.false_eq_true, ite_false, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hσ)).mpr h1
    · exact h2
  · cases b
    · have hc : 0 < ‖c‖ := norm_pos_iff.mpr (hb rfl)
      simp only [max_distance, Bool.false_eq_true, ite_false, norm_div, norm_zero]
      rw [lt_max_iff]; right
      rw [lt_div_iff₀ (norm_pos_iff.mpr hσ)]
      nlinarith
    · simp only [max_distance, ite_true, norm_zero]
      exact lt_max_of_lt_right h1

lemma log_norm_bool_select_eq_E {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖) :
    Real.log ‖max_distance b c σ‖ = E (gamma_from_bool b c) (Real.log ‖σ‖) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  cases b
  · simp only [max_distance, gamma_from_bool, Bool.false_eq_true, ite_false, norm_div, E, real_part_mk, int_part_mk]
    rw [Real.log_div (norm_ne_zero_iff.mpr (hb rfl)) (norm_ne_zero_iff.mpr hσ)]
    push_cast; ring
  · simp [max_distance, gamma_from_bool, E, real_part_mk, int_part_mk]

lemma v_zero_rho_eq_v_zero_iota_rho (H : valuation_family_structure D z c) {ρ : PadicAlgCl p} (hA : good_sequence_properties c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (ι ρ) := by
  have h := H.iterated_derivation_evaluation 0 ρ hA X
  simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
    sub_zero] at h
  have hρ : H.v 0 ρ (ι ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hA.2.1)
  rw [map_div₀, div_eq_one_iff_eq hρ] at h
  exact h

lemma v_zero_aeval_expansion (H : valuation_family_structure D z c) {ρ : PadicAlgCl p} (hA : good_sequence_properties c 0 ρ) (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) = P.support.sup fun n => H.v 0 ρ (ι (P.coeff n) * z ^ n) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have h_one_le_rho : (ι ρ) ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have h := H.iterated_derivation_evaluation 0 ρ hA (P.comp (C ρ * X))
  have e1 : aeval ((z - ι 0) / ι ρ) (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]; congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have e2 : (P.comp (C ρ * X)).support = P.support := by
    ext n; simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, hρ]
  rw [e1, e2] at h
  rw [h]
  refine Finset.sup_congr rfl fun n _ => ?_
  rw [comp_C_mul_X_coeff, map_mul, map_mul, map_pow, map_mul, map_pow, map_pow, v_zero_rho_eq_v_zero_iota_rho H hA]

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def asymptotic_valuation_property (g : F) (γ : Γ) : Prop :=
  g ≠ 0 ∧ γ ≠ 0 ∧ ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, log_cubed_bound (flat_case_split H b σ g) = E γ (Real.log ‖σ‖)

include H hb in
lemma sc_growth_condition_eventually : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, good_sequence_properties c 0 (max_distance b c σ) ∧ ‖c‖ < ‖σ‖ := by
  filter_upwards [eventually_norm_between H.thin] with σ hσ
  exact ⟨bool_select_satisfies_condition hb hσ.1 hσ.2, hσ.1⟩

lemma valuation_with_bool_select_ne_zero {σ : PadicAlgCl p} {g : F} (hg : g ≠ 0) : flat_case_split H b σ g ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hg

lemma valuation_with_bool_select_zero (σ : PadicAlgCl p) (g : F) : valuation_int_part (flat_case_split H b σ g) = 0 := H.real _ _ g

lemma eval_lt_of_gamma_lt {g h : F} {γ γ' : Γ} (hg : asymptotic_valuation_property H b g γ) (hh : asymptotic_valuation_property H b h γ')
    (hlt : γ < γ') : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, flat_case_split H b σ g < flat_case_split H b σ h := by
  filter_upwards [hg.2.2, hh.2.2, log_norm_tendsto_zero.eventually (eventually_E_lt_near_zero hg.2.1 hh.2.1 hlt)]
    with σ h1 h2 h3
  rw [order_anti_isomorphism_lt (valuation_with_bool_select_ne_zero H hg.1) (valuation_with_bool_select_ne_zero H hh.1) (by rw [valuation_with_bool_select_zero, valuation_with_bool_select_zero]), h1, h2]
  exact h3

lemma eval_eq_of_gamma_eq {g h : F} {γ : Γ} (hg : asymptotic_valuation_property H b g γ) (hh : asymptotic_valuation_property H b h γ) :
    ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, flat_case_split H b σ g = flat_case_split H b σ h := by
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [order_anti_isomorphism_eq (valuation_with_bool_select_ne_zero H hg.1) (valuation_with_bool_select_ne_zero H hh.1) (by rw [valuation_with_bool_select_zero, valuation_with_bool_select_zero]), h1, h2]

lemma eval_le_of_gamma_le {g h : F} {γ γ' : Γ} (hg : asymptotic_valuation_property H b g γ) (hh : asymptotic_valuation_property H b h γ')
    (hle : γ ≤ γ') : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, flat_case_split H b σ g ≤ flat_case_split H b σ h := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (eval_lt_of_gamma_lt H hg hh hlt).mono fun _ h => h.le
  · exact (eval_eq_of_gamma_eq H hg hh).mono fun _ h => h.le

lemma grade_unique {g : F} {γ γ' : Γ} (h1 : asymptotic_valuation_property H b g γ) (h2 : asymptotic_valuation_property H b g γ') :
    γ = γ' := by
  rcases lt_trichotomy γ γ' with h | h | h
  · obtain ⟨σ, hσ⟩ := (eval_lt_of_gamma_lt H h1 h2 h).exists; exact absurd hσ (lt_irrefl _)
  · exact h
  · obtain ⟨σ, hσ⟩ := (eval_lt_of_gamma_lt H h2 h1 h).exists; exact absurd hσ (lt_irrefl _)

lemma embedding_grade {t : PadicAlgCl p} (ht : t ≠ 0) :
    asymptotic_valuation_property H b (ι t) (mk (Real.log ‖t‖) 0) := by
  refine ⟨(_root_.map_ne_zero _).mpr ht, mk_nonzero _ _, Filter.Eventually.of_forall fun σ => ?_⟩
  simp only [flat_case_split, H.norm, E, real_part_mk, int_part_mk]; simp

include hb in
lemma z_has_grade_gamma : asymptotic_valuation_property H b z (gamma_from_bool b c) := by
  have key : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, log_cubed_bound (flat_case_split H b σ z) = E (gamma_from_bool b c) (Real.log ‖σ‖) := by
    filter_upwards [sc_growth_condition_eventually H hb] with σ hσ
    simp only [flat_case_split]; rw [v_zero_rho_eq_v_zero_iota_rho H hσ.1, H.norm, log_norm_bool_select_eq_E hb hσ.2]
  refine ⟨?_, by unfold gamma_from_bool; split <;> exact mk_nonzero _ _, key⟩
  rintro rfl
  obtain ⟨σ, hσ⟩ := (sc_growth_condition_eventually H hb).exists
  have := v_zero_rho_eq_v_zero_iota_rho H hσ.1
  rw [map_zero] at this
  exact (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hσ.1.2.1) this.symm

lemma grade_mul {g h : F} {γ γ' : Γ} (hg : asymptotic_valuation_property H b g γ) (hh : asymptotic_valuation_property H b h γ') :
    asymptotic_valuation_property H b (g * h) (γ * γ') := by
  refine ⟨mul_ne_zero hg.1 hh.1, mul_ne_zero hg.2.1 hh.2.1, ?_⟩
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [map_mul, first_component_multiplicative (valuation_with_bool_select_ne_zero H hg.1) (valuation_with_bool_select_ne_zero H hh.1), h1, h2, E_mul hg.2.1 hh.2.1]

lemma grade_inv {g : F} {γ : Γ} (hg : asymptotic_valuation_property H b g γ) : asymptotic_valuation_property H b g⁻¹ γ⁻¹ := by
  refine ⟨inv_ne_zero hg.1, inv_ne_zero hg.2.1, ?_⟩
  filter_upwards [hg.2.2] with σ h1
  rw [map_inv₀, component_inv (valuation_with_bool_select_ne_zero H hg.1), h1, E_inv hg.2.1]

lemma grade_one : asymptotic_valuation_property H b 1 1 := by
  refine ⟨one_ne_zero, one_ne_zero, Filter.Eventually.of_forall fun σ => ?_⟩
  rw [map_one, gamma_one_eq_mk_zero_zero]; simp [E, real_part_mk, int_part_mk]

lemma grade_pow {g : F} {γ : Γ} (hg : asymptotic_valuation_property H b g γ) (n : ℕ) : asymptotic_valuation_property H b (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact grade_one H
  | succ n ih => simp only [pow_succ]; exact grade_mul H ih hg

lemma grade_sup_of_finset {x : F} (s : Finset ℕ) (hs : s.Nonempty) (y : ℕ → F) (γ : ℕ → Γ)
    (hy : ∀ n ∈ s, asymptotic_valuation_property H b (y n) (γ n))
    (hx : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, flat_case_split H b σ x = s.sup fun n => flat_case_split H b σ (y n)) :
    asymptotic_valuation_property H b x (s.sup γ) := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s γ hs
  have hsup : s.sup γ = γ m := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, ∀ n ∈ s, flat_case_split H b σ (y n) ≤ flat_case_split H b σ (y m) :=
    (Filter.eventually_all_finset s).mpr fun n hn =>
      eval_le_of_gamma_le H (hy n hn) (hy m hm) (hmax n hn)
  have hxm : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, flat_case_split H b σ x = flat_case_split H b σ (y m) := by
    filter_upwards [hx, homogeneous_form_eval_diophantine_approximation_main_2] with σ h1 h2
    rw [h1]
    exact le_antisymm (Finset.sup_le h2) (Finset.le_sup (f := fun n => flat_case_split H b σ (y n)) hm)
  rw [hsup]
  refine ⟨?_, (hy m hm).2.1, ?_⟩
  · rintro rfl
    obtain ⟨σ, hσ⟩ := hxm.exists
    rw [map_zero] at hσ
    exact valuation_with_bool_select_ne_zero H (hy m hm).1 hσ.symm
  · filter_upwards [hxm, (hy m hm).2.2] with σ h1 h2
    rw [h1, h2]

lemma gamma_is_valuation (hb : b = false → c ≠ 0) : Val (p := p) (gamma_from_bool b c) := by
  cases b
  · exact ⟨c, hb rfl, by simp [gamma_from_bool, real_part_mk]⟩
  · exact ⟨1, one_ne_zero, by simp [gamma_from_bool, real_part_mk]⟩

lemma gamma_from_bool_nonzero : gamma_from_bool b c ≠ 0 := by unfold gamma_from_bool; split <;> exact mk_nonzero _ _

def poly_grade (b : Bool) (c : PadicAlgCl p) (P : (PadicAlgCl p)[X]) : Γ :=
  P.support.sup fun n => mk (Real.log ‖P.coeff n‖) 0 * gamma_from_bool b c ^ n

include hb in
lemma aeval_z_grade {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : asymptotic_valuation_property H b (aeval z P) (poly_grade b c P) := by
  refine grade_sup_of_finset H P.support (nonempty_support_iff.mpr hP) (fun n => ι (P.coeff n) * z ^ n) _
    (fun n hn => grade_mul H (embedding_grade H (Polynomial.mem_support_iff.mp hn))
      (grade_pow H (z_has_grade_gamma H hb) n)) ?_
  filter_upwards [sc_growth_condition_eventually H hb] with σ hσ
  exact v_zero_aeval_expansion H hσ.1 P

include hb in
lemma poly_grade_is_valuation {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : Val (p := p) (poly_grade b c P) :=
  val_finset_sup _ (nonempty_support_iff.mpr hP) _ fun n hn =>
    val_mul_on_sub (mk_nonzero _ _) (pow_ne_zero _ gamma_from_bool_nonzero)
      (val_mk_log_norm (Polynomial.mem_support_iff.mp hn)) (valuation_preserves_power gamma_from_bool_nonzero (gamma_is_valuation hb) n)

include hb in
lemma exists_valuation_witness {g : F} (hg : g ≠ 0) : ∃ γ, asymptotic_valuation_property H b g γ ∧ Val (p := p) γ := by
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨h_prime_order, h_sigma_exists⟩ := (sc_growth_condition_eventually H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ h_sigma_exists.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ h_sigma_exists.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hP : P ≠ 0 := by rintro rfl; simp at hPz
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with h_u_exists_2
  have hu0 : u ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hu : asymptotic_valuation_property H b u 1 := by
    refine ⟨hu0, one_ne_zero, ?_⟩
    filter_upwards [sc_growth_condition_eventually H hb] with σ hσ
    have h := h1 0 _ hσ.1
    have e : u = (u - 1) + 1 := by ring
    have h' : flat_case_split H b σ u = 1 := by
      simp only [flat_case_split]
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h), map_one]
    rw [h', gamma_one_eq_mk_zero_zero]; simp [E, real_part_mk, int_part_mk]
  have hg' : g = u * aeval z P * (aeval z Q)⁻¹ := by
    rw [h_u_exists_2]; field_simp
  refine ⟨1 * poly_grade b c P * (poly_grade b c Q)⁻¹, ?_, ?_⟩
  · rw [hg']
    exact grade_mul H (grade_mul H hu (aeval_z_grade H hb hP)) (grade_inv H (aeval_z_grade H hb hQ))
  · have hP0 := (aeval_z_grade H hb hP).2.1
    have h_log_height_nonneg_2 := (aeval_z_grade H hb hQ).2.1
    exact val_mul_on_sub (mul_ne_zero one_ne_zero hP0) (inv_ne_zero h_log_height_nonneg_2)
      (val_mul_on_sub one_ne_zero hP0 val_maps_to_zero (poly_grade_is_valuation hb hP)) (val_inv_ordered_group_valuation_lemmas h_log_height_nonneg_2 (poly_grade_is_valuation hb hQ))

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def digit_as_fin (g : F) : Γ := if h : ∃ γ, asymptotic_valuation_property H b g γ then h.choose else 0

include hb in
lemma valuation_of_witness {g : F} (hg : g ≠ 0) : asymptotic_valuation_property H b g (digit_as_fin H b g) := by
  have h : ∃ γ, asymptotic_valuation_property H b g γ := let ⟨γ, h, _⟩ := exists_valuation_witness H hb hg; ⟨γ, h⟩
  simp only [digit_as_fin, h, dite_true]; exact h.choose_spec

lemma valuation_of_zero_ordered_group_valuation_lemmas : digit_as_fin H b 0 = 0 := by
  have : ¬ ∃ γ, asymptotic_valuation_property H b 0 γ := fun ⟨_, h⟩ => h.1 rfl
  simp only [digit_as_fin, this, dite_false]

include hb in
lemma valuation_of_unique {g : F} {γ : Γ} (h : asymptotic_valuation_property H b g γ) : digit_as_fin H b g = γ :=
  grade_unique H (valuation_of_witness H hb h.1) h

include hb in
lemma valuation_of_monotone {x y : F} (h : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, flat_case_split H b σ x ≤ flat_case_split H b σ y) :
    digit_as_fin H b x ≤ digit_as_fin H b y := by
  by_cases hx : x = 0
  · rw [hx, valuation_of_zero_ordered_group_valuation_lemmas]; exact zero_le
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero, le_zero_iff] at hσ
    exact absurd hσ (valuation_with_bool_select_ne_zero H hx)
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (eval_lt_of_gamma_lt H (valuation_of_witness H hb hy) (valuation_of_witness H hb hx) hc)).exists
  exact absurd h1 (not_le.mpr h2)

include hb in
lemma valuation_of_strict_mono {x y : F} (h : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, flat_case_split H b σ x < flat_case_split H b σ y) :
    digit_as_fin H b x < digit_as_fin H b y := by
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero] at hσ
    exact absurd hσ not_lt_zero
  by_cases hx : x = 0
  · rw [hx, valuation_of_zero_ordered_group_valuation_lemmas]; exact zero_lt_iff.mpr (valuation_of_witness H hb hy).2.1
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (eval_le_of_gamma_le H (valuation_of_witness H hb hy) (valuation_of_witness H hb hx) hc)).exists
  exact absurd h1 (not_lt.mpr h2)

include hb in
lemma valuation_le_implies_eventually_le {x y : F} (h : digit_as_fin H b x ≤ digit_as_fin H b y) :
    ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, flat_case_split H b σ x ≤ flat_case_split H b σ y := by
  by_cases hx : x = 0
  · subst hx; exact Filter.Eventually.of_forall fun σ => by rw [map_zero]; exact zero_le
  by_cases hy : y = 0
  · subst hy; rw [valuation_of_zero_ordered_group_valuation_lemmas, le_zero_iff] at h; exact absurd h (valuation_of_witness H hb hx).2.1
  exact eval_le_of_gamma_le H (valuation_of_witness H hb hx) (valuation_of_witness H hb hy) h

variable (b) in
include hb in
def index_map_apply : Valuation F Γ where
  toFun := digit_as_fin H b
  map_zero' := valuation_of_zero_ordered_group_valuation_lemmas H
  map_one' := valuation_of_unique H hb (grade_one H)
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg, valuation_of_zero_ordered_group_valuation_lemmas]
    by_cases hh : h = 0
    · simp [hh, valuation_of_zero_ordered_group_valuation_lemmas]
    exact valuation_of_unique H hb (grade_mul H (valuation_of_witness H hb hg) (valuation_of_witness H hb hh))
  map_add_le_max' g h := by
    rcases le_total (digit_as_fin H b g) (digit_as_fin H b h) with hgh | hgh
    · refine le_trans (valuation_of_monotone H hb ?_) (le_max_right _ _)
      filter_upwards [valuation_le_implies_eventually_le H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le hσ le_rfl)
    · refine le_trans (valuation_of_monotone H hb ?_) (le_max_left _ _)
      filter_upwards [valuation_le_implies_eventually_le H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le le_rfl hσ)

lemma valuation_instance_coe (g : F) : index_map_apply H b hb g = digit_as_fin H b g := rfl

lemma compatible_valuation_embedding_le_one {t : PadicAlgCl p} (ht : t ≠ 0) : index_map_apply H b hb (ι t) = mk (Real.log ‖t‖) 0 :=
  valuation_of_unique H hb (embedding_grade H ht)

lemma valuation_of_z : index_map_apply H b hb z = gamma_from_bool b c := valuation_of_unique H hb (z_has_grade_gamma H hb)

lemma valuation_of_aeval_ordered_group_valuation_lemmas {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    index_map_apply H b hb (aeval z P) = P.support.sup fun n => index_map_apply H b hb (ι (P.coeff n)) * index_map_apply H b hb z ^ n := by
  rw [valuation_instance_coe, valuation_of_unique H hb (aeval_z_grade H hb hP), poly_grade]
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [compatible_valuation_embedding_le_one H hb (Polynomial.mem_support_iff.mp hn), valuation_of_z]

lemma nonzero_ordered_group_valuation_lemmas : valuation_int_part (gamma_from_bool b c) ≠ 0 := by
  unfold gamma_from_bool; split <;> simp [int_part_mk]

lemma division_approximation {P Q : (PadicAlgCl p)[X]} (hQ : Q ≠ 0)
    (hle : index_map_apply H b hb (aeval z P) ≤ index_map_apply H b hb (aeval z Q)) :
    ∃ t, index_map_apply H b hb (aeval z P - ι t * aeval z Q) < index_map_apply H b hb (aeval z Q) := by
  set W := index_map_apply H b hb with hW
  have w_aeval_ne_zero : W (aeval z Q) ≠ 0 := by
    rw [hW, valuation_instance_coe, valuation_of_unique H hb (aeval_z_grade H hb hQ)]; exact (aeval_z_grade H hb hQ).2.1
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨0, by simpa using hlt⟩
  have hz : W z ≠ 0 := by rw [hW, valuation_of_z]; exact gamma_from_bool_nonzero
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Q.support
    (fun n => W (ι (Q.coeff n)) * W z ^ n) (nonempty_support_iff.mpr hQ)
  have h_good_pair : W (aeval z Q) = W (ι (Q.coeff j)) * W z ^ j := by
    rw [hW, valuation_of_aeval_ordered_group_valuation_lemmas H hb hQ]
    exact le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f := fun n => W (ι (Q.coeff n)) * W z ^ n) hj)
  have valuation_p2_bound : ∀ R : (PadicAlgCl p)[X], ∀ n,
      W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z R) := by
    intro R n
    by_cases hn : R.coeff n = 0
    · rw [hn, map_zero, map_zero, zero_mul]; exact zero_le
    have hR : R ≠ 0 := by rintro rfl; simp at hn
    rw [hW, valuation_of_aeval_ordered_group_valuation_lemmas H hb hR]
    exact Finset.le_sup (f := fun n => W (ι (R.coeff n)) * W z ^ n)
      (Polynomial.mem_support_iff.mpr hn)
  have h_coeff_ne_zero_2 : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hpos : ∀ n : ℕ, 0 < W z ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hz)
  have one_minus_eps_commutes_with_ad : 0 < W (ι (Q.coeff j)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr h_coeff_ne_zero_2))
  set t := P.coeff j / Q.coeff j with h_t_def
  have ht : W (ι t) ≤ 1 := by
    have h1 := valuation_p2_bound P j
    rw [heq, h_good_pair, mul_le_mul_iff_left₀ (hpos j)] at h1
    have e : ι (P.coeff j) = ι t * ι (Q.coeff j) := by
      rw [← map_mul, h_t_def, div_mul_cancel₀ _ h_coeff_ne_zero_2]
    rw [e, map_mul] at h1
    have h2 : W (ι t) * W (ι (Q.coeff j)) ≤ 1 * W (ι (Q.coeff j)) := by rwa [one_mul]
    exact (mul_le_mul_iff_left₀ one_minus_eps_commutes_with_ad).mp h2
  set R := P - C t * Q with h_rho_def
  have h_witness_7 : aeval z R = aeval z P - ι t * aeval z Q := by
    simp [h_rho_def, map_sub, map_mul, aeval_C]
  refine ⟨t, ?_⟩
  rw [← h_witness_7]
  by_cases r_nonneg : R = 0
  · rw [r_nonneg, map_zero, map_zero]; exact zero_lt_iff.mpr w_aeval_ne_zero
  have log_height_bound : ∀ n ∈ R.support, W (ι (R.coeff n)) * W z ^ n < W (aeval z Q) := by
    intro n hn
    have hn' : R.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    have h_deg : ι (R.coeff n) = ι (P.coeff n) - ι t * ι (Q.coeff n) := by
      rw [h_rho_def, coeff_sub, coeff_C_mul, map_sub, map_mul]
    have hnj : n ≠ j := by
      rintro rfl; apply hn'
      rw [h_rho_def, coeff_sub, coeff_C_mul, h_t_def, div_mul_cancel₀ _ h_coeff_ne_zero_2, sub_self]
    have hA : W (ι (P.coeff n)) * W z ^ n ≤ W (aeval z Q) := heq ▸ valuation_p2_bound P n
    have hB : W (ι t * ι (Q.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [map_mul, mul_assoc]; exact le_trans (mul_le_of_le_one_left' ht) (valuation_p2_bound Q n)
    have hle' : W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [h_deg]
      rcases le_total (W (ι (P.coeff n))) (W (ι t * ι (Q.coeff n))) with h | h
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le h le_rfl))) hB
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le le_rfl h))) hA
    refine lt_of_le_of_ne hle' fun h => hnj ?_
    have hc0 : W (ι (R.coeff n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hn')
    have specialized_chart_implication := congrArg valuation_int_part h
    rw [h_good_pair, second_component_multiplicative hc0 (pow_ne_zero _ hz), second_component_multiplicative one_minus_eps_commutes_with_ad.ne' (pow_ne_zero _ hz),
      residue_pow hz, residue_pow hz, hW, compatible_valuation_embedding_le_one H hb hn', compatible_valuation_embedding_le_one H hb h_coeff_ne_zero_2, int_part_mk, int_part_mk,
      valuation_of_z] at specialized_chart_implication
    have := nonzero_ordered_group_valuation_lemmas (b := b) (c := c)
    simp only [zero_add] at specialized_chart_implication
    exact_mod_cast mul_right_cancel₀ this specialized_chart_implication
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup R.support (nonempty_support_iff.mpr r_nonneg)
    (fun n => W (ι (R.coeff n)) * W z ^ n)
  rw [hW, valuation_of_aeval_ordered_group_valuation_lemmas H hb r_nonneg, ← hW, e]
  exact log_height_bound m hm

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

lemma eventually_le_implies_valuation_le {x y : F} (h : ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, flat_case_split H b σ x ≤ flat_case_split H b σ y) :
    index_map_apply H b hb x ≤ index_map_apply H b hb y := valuation_of_monotone H hb h

lemma eventually_le_implies_ae_le {x y : F} (h : index_map_apply H b hb x ≤ index_map_apply H b hb y) :
    ∀ᶠ σ in step_function_structure_entropy_decomposition_determinant p, flat_case_split H b σ x ≤ flat_case_split H b σ y := valuation_le_implies_eventually_le H hb h

lemma modular_count_bound (g : F) (hg1 : index_map_apply H b hb g ≤ 1) : ∃ t, index_map_apply H b hb (g - ι t) < 1 := by
  set W := index_map_apply H b hb with hW
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, map_zero, sub_zero, map_zero]; exact zero_lt_one' Γ⟩
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨h_prime_order, h_sigma_exists⟩ := (sc_growth_condition_eventually H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ h_sigma_exists.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ h_sigma_exists.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with h_u_exists_2
  have hu1 : W (u - 1) < 1 := by
    have := valuation_of_strict_mono H hb (x := u - 1) (y := 1)
      (by filter_upwards [sc_growth_condition_eventually H hb] with σ hσ; rw [map_one]; exact h1 0 _ hσ.1)
    exact lt_of_lt_of_eq this (valuation_of_unique H hb (grade_one H))
  have hu : W u = 1 := by
    have e : u = (u - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hg' : g = u * (aeval z P / aeval z Q) := by rw [h_u_exists_2]; field_simp
  have hPQ : W (aeval z P / aeval z Q) ≤ 1 := by rwa [hg', map_mul, hu, one_mul] at hg1
  have w_aeval_ne_zero : 0 < W (aeval z Q) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hQz)
  have hle : W (aeval z P) ≤ W (aeval z Q) := by
    rw [map_div₀] at hPQ
    have := (mul_le_mul_iff_left₀ w_aeval_ne_zero).mpr hPQ
    rwa [div_mul_cancel₀ _ w_aeval_ne_zero.ne', one_mul] at this
  obtain ⟨t, ht⟩ := division_approximation H hb hQ hle
  refine ⟨t, ?_⟩
  have e : g - ι t = (u - 1) * (aeval z P / aeval z Q) +
      (aeval z P - ι t * aeval z Q) * (aeval z Q)⁻¹ := by
    rw [hg']; field_simp; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hPQ) hu1
  · rw [map_mul, map_inv₀, mul_inv_lt_iff₀ w_aeval_ne_zero, one_mul]; exact ht

end

end ordered_group_valuation_lemmas


theorem ordered_group_valuation_lemmas : germ_existence_with_valuation_bounds_valuation_derivation_framework_2 := by
  intro p _ F _ _ D l z c H b hb
  refine ⟨ordered_group_valuation_lemmas.index_map_apply H.tovaluation_family_structure b hb, ⟨hb, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨r, hr, hP⟩ := ordered_group_valuation_lemmas.eventually_implies_uniform _
      ((ordered_group_valuation_lemmas.valuation_of_witness H.tovaluation_family_structure hb hg).2.2.and (ordered_group_valuation_lemmas.sc_growth_condition_eventually H.tovaluation_family_structure hb))
    refine ⟨r, hr, fun ρ hA h_exp_ineq => ?_⟩
    have h_rho_lower_bound : ‖c‖ < ‖ρ‖ := by
      have := hA.2.2.2; rwa [norm_zero, max_eq_right (norm_nonneg ρ)] at this
    have h_delta_bound_4 : ρ ≠ 0 := hA.2.1
    have hσ1 : ‖if b then ρ else c / ρ‖ < 1 := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr h_delta_bound_4)).mpr h_rho_lower_bound
      · exact hA.2.2.1
    have e : ordered_group_valuation_lemmas.max_distance b c (if b then ρ else c / ρ) = ρ := by
      cases b
      · simp [ordered_group_valuation_lemmas.max_distance, div_div_cancel₀ (hb rfl)]
      · simp [ordered_group_valuation_lemmas.max_distance]
    have h := (hP _ h_exp_ineq hσ1).1
    simp only [ordered_group_valuation_lemmas.flat_case_split, e] at h
    rw [h]; rfl
  · have hap : ∀ᶠ σ in ordered_group_valuation_lemmas.step_function_structure_entropy_decomposition_determinant p,
        approximation_sequence p (ordered_group_valuation_lemmas.flat_case_split H.tovaluation_family_structure b σ) (H.δ 0) := by
      filter_upwards [ordered_group_valuation_lemmas.sc_growth_condition_eventually H.tovaluation_family_structure hb] with σ hσ
      exact H.ap 0 _ hσ.1
    refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
    · rcases le_total (ordered_group_valuation_lemmas.index_map_apply H.tovaluation_family_structure b hb g) (ordered_group_valuation_lemmas.index_map_apply H.tovaluation_family_structure b hb h)
        with hgh | hgh
      · rw [max_eq_right hgh, ← map_mul]
        refine ordered_group_valuation_lemmas.eventually_le_implies_valuation_le H.tovaluation_family_structure hb ?_
        filter_upwards [hap, ordered_group_valuation_lemmas.eventually_le_implies_ae_le H.tovaluation_family_structure hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_right hσ, ← map_mul] at this
      · rw [max_eq_left hgh, ← map_mul]
        refine ordered_group_valuation_lemmas.eventually_le_implies_valuation_le H.tovaluation_family_structure hb ?_
        filter_upwards [hap, ordered_group_valuation_lemmas.eventually_le_implies_ae_le H.tovaluation_family_structure hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_left hσ, ← map_mul] at this
    · rw [← map_mul, ← map_mul]
      refine ordered_group_valuation_lemmas.eventually_le_implies_valuation_le H.tovaluation_family_structure hb ?_
      filter_upwards [hap] with σ hA
      have := hA.mul g h
      rwa [← map_mul, ← map_mul] at this
    · rw [← map_mul]
      refine ordered_group_valuation_lemmas.eventually_le_implies_valuation_le H.tovaluation_family_structure hb ?_
      filter_upwards [hap] with σ hA
      have := hA.prime
      rwa [← map_mul] at this
  · intro g
    by_cases hg : g = 0
    · refine ⟨0, ?_, by simp [hg]⟩
      rw [hg, map_zero]; simp [log_cubed_bound]
    · obtain ⟨γ, hγ, t, ht, e⟩ := ordered_group_valuation_lemmas.exists_valuation_witness H.tovaluation_family_structure hb hg
      refine ⟨t, ?_, by simp [ht, hg]⟩
      rw [ordered_group_valuation_lemmas.valuation_instance_coe, ordered_group_valuation_lemmas.valuation_of_unique H.tovaluation_family_structure hb hγ, e]
  · exact fun g hg => ordered_group_valuation_lemmas.modular_count_bound H.tovaluation_family_structure hb g hg

end bounded_height_framework.valuation_derivation_framework
