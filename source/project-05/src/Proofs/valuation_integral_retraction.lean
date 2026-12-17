module
public import Proofs.valuation_ring_specialization
public import Proofs.taylor_valuation_subring
public import Proofs.valuation_subring_approximation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.valuation_subring_approximation_4
open MvPolynomial

theorem valuation_of_natural_number_le_one_valuation_subring_approximation_2 {E : Type} [Field E] (O : ValuationSubring E) (m : ℕ) :
    O.valuation (m : E) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (natCast_mem O m)

theorem valuation_of_linear_combination_bounded {E ι : Type} [Field E] [Fintype ι] (O : ValuationSubring E) {c h : ι → E}
    {γ : O.ValueGroup} (hc : ∀ i, c i ∈ O) (hh : ∀ i, O.valuation (h i) ≤ γ) :
    O.valuation (∑ i, c i * h i) ≤ γ :=
  O.valuation.map_sum_le fun i _ => by
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hc i))) (hh i)

theorem valuation_integral_mul_le {E : Type} [Field E] (O : ValuationSubring E) {c h : E} {γ : O.ValueGroup}
    (hc : c ∈ O) (hh : O.valuation h ≤ γ) : O.valuation (c * h) ≤ γ := by
  rw [map_mul]
  exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)) hh

theorem valuation_of_coprime_natural_number_is_one {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (h_selector_def : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  refine le_antisymm (valuation_of_natural_number_le_one_valuation_subring_approximation_2 O m) (not_lt.1 fun hlt => ?_)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hm)))
  have hab' : (a : E) * (m : E) + (b : E) * (p : E) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → E) hab
  have hint : ∀ z : ℤ, O.valuation (z : E) ≤ 1 := fun z => (O.valuation_le_one_iff _).2 (intCast_mem O z)
  have : O.valuation (1 : E) < 1 := by
    rw [← hab']
    refine lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hlt
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) h_selector_def
  simp at this

theorem eval_commutes_with_field_automorphism {E σ F : Type} [Field E] [Fintype σ] [CommRing F] [Algebra F E] (τ : E ≃ₐ[F] E)
    (q : MvPolynomial σ E) (hq : ∀ m, τ (q.coeff m) = q.coeff m) (x : σ → E) :
    eval (fun i => τ (x i)) q = τ (eval x q) := by
  simp only [MvPolynomial.eval_eq, map_sum, map_mul, map_prod, map_pow, hq]

structure integral_retraction_data_structure (S : number_field_setup) (O : ValuationSubring S.E) extends filtration_data_structure_submodule_filtration_floor_decomposition S O where
  n : ℕ
  f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E
  S₀ : AddSubgroup (S.G.pointed_stalk_hom S.E)
  G₀ : AddSubgroup (S.G.pointed_stalk_hom S.E)
  n_ne_zero : n ≠ 0
  eval_f_eq_e : ∀ l, eval e (f l) = e l
  coeff_mem : ∀ l m, (f l).coeff m ∈ O
  le : S₀ ≤ G₀
  retract : ∀ p ∈ G₀, ∀ x, p.compatibility_condition_extension_data_boundedness x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.pointed_stalk_hom S.E,
    p'.compatibility_condition_extension_data_boundedness (fun l => eval x (f l)) ∧ p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).compatibility_condition_extension_data_boundedness y → y o = 1 →
      eval y (f o) ≠ 0 → p'.compatibility_condition_extension_data_boundedness fun l => eval y (f l)

namespace integral_retraction_data_structure
variable {S : number_field_setup} {O : ValuationSubring S.E} (R : integral_retraction_data_structure S O)

def choose_integral_root (l : Fin (S.r + 1)) : Fin (S.r + 1) → S.E :=
  (taylor_approx_coefficients_in_subring O (R.f l) (R.coeff_mem l) R.e R.integral).choose

theorem root_mem (l i : Fin (S.r + 1)) : R.choose_integral_root l i ∈ O :=
  (taylor_approx_coefficients_in_subring O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.1 i

def linear_2 (l i : Fin (S.r + 1)) : S.E := R.choose_integral_root l i - R.e l * R.choose_integral_root R.o i

theorem component_in_admissible_set (l i : Fin (S.r + 1)) : R.linear_2 l i ∈ O :=
  sub_mem (R.root_mem l i) (mul_mem (R.integral l) (R.root_mem R.o i))

def constant_1 (X : S.G.pointed_stalk_hom S.E) : S.G.pointed_stalk_hom S.E :=
  open Classical in
  if h : ∃ Y : S.G.pointed_stalk_hom S.E, Y.compatibility_condition_extension_data_boundedness fun l => eval (R.pad_with_one X) (R.f l) then h.choose else 0

def distance_p1X_2L (X : S.G.pointed_stalk_hom S.E) : O.ValueGroup := R.size (R.constant_1 X)

theorem approx {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.pad_with_one X) (R.f l) - R.e l - ∑ i, R.choose_integral_root l i * (R.pad_with_one X i - R.e i)) ≤
      R.size X * R.size X := by
  have h := (taylor_approx_coefficients_in_subring O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.2 (R.size X)
    (R.pad_with_one X - R.e) hX.unit_valued_implies_size_lt_one.le ((R.size_le_iff_valuation_bound _ _).1 le_rfl)
  simpa [choose_integral_root, R.eval_f_eq_e] using h

theorem eval_minus_e_valuation_bound {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.pad_with_one X) (R.f l) - R.e l) ≤ R.size X := by
  have h1 := le_trans (R.approx hX l) (mul_le_of_le_one_left' hX.unit_valued_implies_size_lt_one.le)
  have h2 := valuation_of_linear_combination_bounded O (R.root_mem l) ((R.size_le_iff_valuation_bound X _).1 le_rfl)
  simpa using O.valuation.map_add_le h1 h2

theorem eval_at_zero_minus_one_valuation_bound {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) :
    O.valuation (eval (R.pad_with_one X) (R.f R.o) - 1) ≤ R.size X := by
  simpa [R.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1] using R.eval_minus_e_valuation_bound hX R.o

theorem eval_at_zero_is_unit {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) :
    O.valuation (eval (R.pad_with_one X) (R.f R.o)) = 1 := by
  have h := lt_of_le_of_lt (R.eval_at_zero_minus_one_valuation_bound hX) hX.unit_valued_implies_size_lt_one
  rw [← map_one O.valuation] at h ⊢
  exact Valuation.map_eq_of_sub_lt _ h

theorem eval_at_zero_nonzero {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) : eval (R.pad_with_one X) (R.f R.o) ≠ 0 := by
  intro h
  have := R.eval_at_zero_is_unit hX
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem normalize_unique {X Y : S.G.pointed_stalk_hom S.E} (hY : Y.compatibility_condition_extension_data_boundedness fun l => eval (R.pad_with_one X) (R.f l)) : R.constant_1 X = Y := by
  have h : ∃ Y : S.G.pointed_stalk_hom S.E, Y.compatibility_condition_extension_data_boundedness fun l => eval (R.pad_with_one X) (R.f l) := ⟨Y, hY⟩
  rw [constant_1, dif_pos h]
  exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext h.choose_spec hY

theorem normalize_satisfies_conditions {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) :
    (R.constant_1 X).compatibility_condition_extension_data_boundedness (fun l => eval (R.pad_with_one X) (R.f l)) ∧ R.constant_1 X - R.n • X ∈ R.S₀ := by
  obtain ⟨p', hp', hsub, -⟩ := R.retract X hG _ hX.map_4.1 hX.map_4.2 (R.eval_at_zero_nonzero hX)
  rw [R.normalize_unique hp']
  exact ⟨hp', hsub⟩

theorem indicator_function_unfold {X X' : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) (hX' : R.choice_admissibility X')
    (hs : X' - X ∈ R.S₀) : R.constant_1 X' = R.constant_1 X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.map_4.1 hX.map_4.2 (R.eval_at_zero_nonzero hX)
  have h := hinv (X' - X) hs (R.pad_with_one X') (by simpa using hX'.map_4.1) hX'.map_4.2 (R.eval_at_zero_nonzero hX')
  rw [R.normalize_unique hp', R.normalize_unique h]

theorem normalize_properties {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) :
    (R.constant_1 X).compatibility_condition_extension_data_boundedness (R.pad_with_one (R.constant_1 X)) ∧ R.pad_with_one (R.constant_1 X) R.o = 1 ∧
      R.pad_with_one (R.constant_1 X) = fun l => (eval (R.pad_with_one X) (R.f R.o))⁻¹ * eval (R.pad_with_one X) (R.f l) := by
  have kernel_nonzero := R.eval_at_zero_nonzero hX
  have hh := (R.normalize_satisfies_conditions hX hG).1.smul (inv_ne_zero kernel_nonzero)
  have ho : ((eval (R.pad_with_one X) (R.f R.o))⁻¹ • fun l => eval (R.pad_with_one X) (R.f l)) R.o = 1 := by
    simp [kernel_nonzero]
  have hc := R.selected_eq_witness hh ho
  refine ⟨hc ▸ hh, hc ▸ ho, ?_⟩
  rw [hc]
  rfl

theorem normalize_eval_approx_bound {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) (l : Fin (S.r + 1)) :
    O.valuation (R.pad_with_one (R.constant_1 X) l - R.e l - ∑ i, R.linear_2 l i * (R.pad_with_one X i - R.e i)) ≤
      R.size X * R.size X := by
  have kernel_nonzero := R.eval_at_zero_nonzero hX
  have hvo := R.eval_at_zero_is_unit hX
  set γ := R.size X
  set box_projection_property := eval (R.pad_with_one X) (R.f R.o)
  set weight_support_and_adic_conditions := eval (R.pad_with_one X) (R.f l)
  set al := ∑ i, R.choose_integral_root l i * (R.pad_with_one X i - R.e i)
  set option_sign_int := ∑ i, R.choose_integral_root R.o i * (R.pad_with_one X i - R.e i)
  have hγ : γ ≤ 1 := hX.unit_valued_implies_size_lt_one.le
  have h_bound_11 : γ * γ ≤ γ := mul_le_of_le_one_left' hγ
  have lead_neq_r : O.valuation (weight_support_and_adic_conditions - R.e l - al) ≤ γ * γ := R.approx hX l
  have hro : O.valuation (box_projection_property - 1 - option_sign_int) ≤ γ * γ := by simpa [R.rename_to_expanded_vars_extension_existence_and_growth_bounds.2.1] using R.approx hX R.o
  have implies_hecke_eigenvec_and_sl2_triple_3 : O.valuation al ≤ γ := valuation_of_linear_combination_bounded O (R.root_mem l) ((R.size_le_iff_valuation_bound X _).1 le_rfl)
  have hao : O.valuation option_sign_int ≤ γ := valuation_of_linear_combination_bounded O (R.root_mem R.o) ((R.size_le_iff_valuation_bound X _).1 le_rfl)
  have valuation_bound : O.valuation (box_projection_property - 1) ≤ γ := R.eval_at_zero_minus_one_valuation_bound hX
  have hsum : ∑ i, R.linear_2 l i * (R.pad_with_one X i - R.e i) = al - R.e l * option_sign_int := by
    show ∑ i, (R.choose_integral_root l i - R.e l * R.choose_integral_root R.o i) * (R.pad_with_one X i - R.e i) =
      ∑ i, R.choose_integral_root l i * (R.pad_with_one X i - R.e i) - R.e l * ∑ i, R.choose_integral_root R.o i * (R.pad_with_one X i - R.e i)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : R.pad_with_one (R.constant_1 X) l - R.e l - ∑ i, R.linear_2 l i * (R.pad_with_one X i - R.e i) =
      box_projection_property⁻¹ * ((weight_support_and_adic_conditions - R.e l - al) - R.e l * (box_projection_property - 1 - option_sign_int) - (al - R.e l * option_sign_int) * (box_projection_property - 1)) := by
    rw [hsum, (R.normalize_properties hX hG).2.2]
    have hinv : box_projection_property⁻¹ * box_projection_property = 1 := inv_mul_cancel₀ kernel_nonzero
    dsimp only
    linear_combination (R.e l + al - R.e l * option_sign_int) * hinv
  rw [key, map_mul, map_inv₀, hvo, inv_one, one_mul]
  refine O.valuation.map_sub_le (O.valuation.map_sub_le lead_neq_r (valuation_integral_mul_le O (R.integral l) hro)) ?_
  rw [map_mul]
  exact mul_le_mul' (O.valuation.map_sub_le implies_hecke_eigenvec_and_sl2_triple_3 (valuation_integral_mul_le O (R.integral l) hao)) valuation_bound

theorem normalize_preserves_hypothesis_and_size {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) :
    R.choice_admissibility (R.constant_1 X) ∧ R.size (R.constant_1 X) ≤ R.size X := by
  have hle : ∀ l, O.valuation (R.pad_with_one (R.constant_1 X) l - R.e l) ≤ R.size X := fun l => by
    have h1 := le_trans (R.normalize_eval_approx_bound hX hG l) (mul_le_of_le_one_left' hX.unit_valued_implies_size_lt_one.le)
    have h2 := valuation_of_linear_combination_bounded O (R.component_in_admissible_set l) ((R.size_le_iff_valuation_bound X _).1 le_rfl)
    simpa using O.valuation.map_add_le h1 h2
  have hc := R.normalize_properties hX hG
  exact ⟨⟨_, hc.1, hc.2.1, fun l => lt_of_le_of_lt (hle l) hX.unit_valued_implies_size_lt_one⟩, (R.size_le_iff_valuation_bound _ _).2 hle⟩

theorem normalize_stays_in_G0 {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) : R.constant_1 X ∈ R.G₀ := by
  have h := R.le (R.normalize_satisfies_conditions hX hG).2
  simpa using R.G₀.add_mem h (R.G₀.nsmul_mem hG R.n)

theorem normalize_zero_is_zero : R.constant_1 0 = 0 := by
  apply R.normalize_unique
  rw [filtration_data_structure_submodule_filtration_floor_decomposition.coordinate_of_zero]
  simpa [R.eval_f_eq_e] using R.compat_bound

theorem vandermonde_product_zero_is_zero : R.distance_p1X_2L 0 = 0 := by
  rw [distance_p1X_2L, normalize_zero_is_zero, filtration_data_structure_submodule_filtration_floor_decomposition.size_zero_x]

theorem bounded_by_size {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) : R.distance_p1X_2L X ≤ R.size X :=
  (R.normalize_preserves_hypothesis_and_size hX hG).2

theorem coeff_map_under_automorphism (τ : S.E ≃ₐ[S.k] S.E) {Y : S.G.pointed_stalk_hom S.E} {y} (hY : Y.compatibility_condition_extension_data_boundedness y) (hy : y R.o = 1) :
    R.pad_with_one (S.base_tag_true τ Y) = fun l => τ (y l) :=
  R.selected_eq_witness (S.G.base_change_map_ideal_hom_spec S.homogeneous (τ : S.E →ₐ[S.k] S.E) hY) (by simp [hy])

theorem galois_fixed_point_of_coeff_invariant (τ : S.E ≃ₐ[S.k] S.E) (hτ : ∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) {X : S.G.pointed_stalk_hom S.E}
    (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) (hs : S.base_tag_true τ X - X ∈ R.S₀) : S.base_tag_true τ (R.constant_1 X) = R.constant_1 X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.map_4.1 hX.map_4.2 (R.eval_at_zero_nonzero hX)
  have g_nonzero_tau : (S.base_tag_true τ X).compatibility_condition_extension_data_boundedness fun l => τ (R.pad_with_one X l) :=
    S.G.base_change_map_ideal_hom_spec S.homogeneous (τ : S.E →ₐ[S.k] S.E) hX.map_4.1
  have h_mem_pair : (X + (S.base_tag_true τ X - X)).compatibility_condition_extension_data_boundedness fun l => τ (R.pad_with_one X l) := by
    simpa using g_nonzero_tau
  have ho : (fun l => τ (R.pad_with_one X l)) R.o = 1 := by simp [hX.map_4.2]
  have hfo : eval (fun l => τ (R.pad_with_one X l)) (R.f R.o) ≠ 0 := by
    rw [eval_commutes_with_field_automorphism τ _ (hτ R.o)]
    exact (map_ne_zero τ).2 (R.eval_at_zero_nonzero hX)
  have h := hinv _ hs _ h_mem_pair ho hfo
  simp only [eval_commutes_with_field_automorphism τ _ (hτ _)] at h
  rw [R.normalize_unique hp']
  exact gluing_data_structure_derivation_height_main.pointed_stalk_hom.compatibility_condition_extension_data_boundedness.ext (S.G.base_change_map_ideal_hom_spec S.homogeneous (τ : S.E →ₐ[S.k] S.E) hp') h

theorem exists_invariant_element_with_given_valuation (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) (hs : ∀ τ ∈ I, S.base_tag_true τ X - X ∈ R.S₀) :
    ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = R.distance_p1X_2L X := by
  obtain ⟨l, hl⟩ := R.size_achieved_by_some_coordinate (R.constant_1 X)
  have hc := R.normalize_properties hX hG
  refine ⟨R.pad_with_one (R.constant_1 X) l - R.e l, fun τ hτ => ?_, hl.symm⟩
  have h := R.coeff_map_under_automorphism τ hc.1 hc.2.1
  rw [R.galois_fixed_point_of_coeff_invariant τ (hI τ hτ).1 hX hG (hs τ hτ)] at h
  rw [map_sub, (hI τ hτ).2 l, ← congrFun h l]

theorem projection_of_scalar_multiple {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) :
    R.constant_1 (R.n • X) = R.constant_1 (R.constant_1 X) := by
  refine R.indicator_function_unfold (R.normalize_preserves_hypothesis_and_size hX hG).1 (R.normalize_stays_in_G0 hX hG) (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ hX R.n).1 ?_
  rw [← neg_sub]
  exact R.S₀.neg_mem (R.normalize_satisfies_conditions hX hG).2

theorem weight_decreases_under_scalar_n {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) : R.distance_p1X_2L (R.n • X) ≤ R.distance_p1X_2L X := by
  rw [distance_p1X_2L, distance_p1X_2L, R.projection_of_scalar_multiple hX hG]
  exact (R.normalize_preserves_hypothesis_and_size (R.normalize_preserves_hypothesis_and_size hX hG).1 (R.normalize_stays_in_G0 hX hG)).2

theorem weight_invariant_under_periodic_scalar {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) {j : ℕ} (hj : j ≠ 0)
    (hper : (R.n ^ j) • X = X) : R.distance_p1X_2L (R.n • X) = R.distance_p1X_2L X := by
  have hk : ∀ k (Y : S.G.pointed_stalk_hom S.E), R.choice_admissibility Y → Y ∈ R.G₀ → R.distance_p1X_2L ((R.n ^ k) • Y) ≤ R.distance_p1X_2L Y := by
    intro k
    induction k with
    | zero => intro Y _ _; simp
    | succ k ih =>
      intro Y hY h_nat_degree_lt
      rw [pow_succ, ← smul_smul]
      exact le_trans (ih _ (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ hY R.n).1 (R.G₀.nsmul_mem h_nat_degree_lt _)) (R.weight_decreases_under_scalar_n hY h_nat_degree_lt)
  refine le_antisymm (R.weight_decreases_under_scalar_n hX hG) ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have h := hk i _ (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ hX R.n).1 (R.G₀.nsmul_mem hG _)
  rwa [smul_smul, ← pow_succ, hper] at h

theorem projection_commutes_with_scalar_multiplication {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.constant_1 (R.n • p • X) = R.constant_1 (p • R.constant_1 X) := by
  refine R.indicator_function_unfold (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ (R.normalize_preserves_hypothesis_and_size hX hG).1 p).1 (R.G₀.nsmul_mem (R.normalize_stays_in_G0 hX hG) _)
    (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ hX p).1 R.n).1 ?_
  rw [smul_comm, ← nsmul_sub, ← neg_sub]
  exact R.S₀.nsmul_mem (R.S₀.neg_mem (R.normalize_satisfies_conditions hX hG).2) _

theorem weight_bound_for_n_scalar_p_multiple {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.distance_p1X_2L (R.n • p • X) ≤ max (O.valuation (p : S.E)) (R.distance_p1X_2L X) * R.distance_p1X_2L X := by
  have hQ := (R.normalize_preserves_hypothesis_and_size hX hG).1
  rw [distance_p1X_2L, R.projection_commutes_with_scalar_multiplication hX hG p]
  exact le_trans (R.normalize_preserves_hypothesis_and_size (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ hQ p).1 (R.G₀.nsmul_mem (R.normalize_stays_in_G0 hX hG) _)).2 (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.size_scalar_mult_bound _ hQ p)

theorem weight_lower_bound_for_n_scalar_p_multiple {X : S.G.pointed_stalk_hom S.E} (hX : R.choice_admissibility X) (hG : X ∈ R.G₀) (p : ℕ)
    (hn : R.distance_p1X_2L (R.n • X) = R.distance_p1X_2L X) (hp : R.distance_p1X_2L X < O.valuation (p : S.E)) :
    O.valuation (p : S.E) * R.distance_p1X_2L X ≤ R.distance_p1X_2L (R.n • p • X) := by
  set γ := R.distance_p1X_2L X with h_gcd_def
  rcases eq_or_ne γ 0 with h0 | h0
  · rw [h0, mul_zero]; exact zero_le'
  set Q := R.constant_1 X
  have hQ := (R.normalize_preserves_hypothesis_and_size hX hG).1
  have term_ypbaid := R.normalize_stays_in_G0 hX hG
  have hpQ := (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ hQ p).1
  have nsmul_mem_2 := R.G₀.nsmul_mem term_ypbaid p
  have h_gamma_bound_4 : γ ≤ 1 := hQ.unit_valued_implies_size_lt_one.le
  have log_height_upper_bound_height_bounds_and_monotonicity : R.size (p • Q) ≤ γ := le_trans (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.size_scalar_mult_bound _ hQ p)
    (mul_le_of_le_one_left' (max_le (valuation_of_natural_number_le_one_valuation_subring_approximation_2 O p) h_gamma_bound_4))
  have psi_q_ne_zero : R.size (R.constant_1 Q) = γ := by rw [← hn, distance_p1X_2L, R.projection_of_scalar_multiple hX hG]
  obtain ⟨l, hl⟩ := R.size_achieved_by_some_coordinate (R.constant_1 Q)
  have h1 := (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ hQ p).2
  have h2 := le_trans (R.normalize_eval_approx_bound hpQ nsmul_mem_2 l) (mul_le_mul' log_height_upper_bound_height_bounds_and_monotonicity log_height_upper_bound_height_bounds_and_monotonicity)
  have h3 := R.normalize_eval_approx_bound hQ term_ypbaid l
  have hmid : O.valuation (∑ i, R.linear_2 l i * (R.pad_with_one (p • Q) i - R.e i - p * (R.pad_with_one Q i - R.e i))) ≤ γ * γ :=
    valuation_of_linear_combination_bounded O (R.component_in_admissible_set l) h1
  have fiber_product_construction : R.pad_with_one (R.constant_1 (p • Q)) l - R.e l - p * (R.pad_with_one (R.constant_1 Q) l - R.e l) =
      (R.pad_with_one (R.constant_1 (p • Q)) l - R.e l - ∑ i, R.linear_2 l i * (R.pad_with_one (p • Q) i - R.e i)) +
      ∑ i, R.linear_2 l i * (R.pad_with_one (p • Q) i - R.e i - p * (R.pad_with_one Q i - R.e i)) -
      p * (R.pad_with_one (R.constant_1 Q) l - R.e l - ∑ i, R.linear_2 l i * (R.pad_with_one Q i - R.e i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have h_j_bound_5 : O.valuation (R.pad_with_one (R.constant_1 (p • Q)) l - R.e l - p * (R.pad_with_one (R.constant_1 Q) l - R.e l)) ≤ γ * γ := by
    rw [fiber_product_construction]
    exact O.valuation.map_sub_le (O.valuation.map_add_le h2 hmid)
      (valuation_integral_mul_le O (natCast_mem O p) h3)
  have h_det_norm_lower_bound : O.valuation ((p : S.E) * (R.pad_with_one (R.constant_1 Q) l - R.e l)) = O.valuation (p : S.E) * γ := by
    rw [map_mul, ← hl, psi_q_ne_zero]
  have hlt : γ * γ < O.valuation (p : S.E) * γ := mul_lt_mul_of_pos_right hp (zero_lt_iff.2 h0)
  have heq := Valuation.map_eq_of_sub_lt _ (lt_of_le_of_lt h_j_bound_5 (h_det_norm_lower_bound ▸ hlt))
  rw [distance_p1X_2L, R.projection_commutes_with_scalar_multiplication hX hG p, ← h_det_norm_lower_bound, ← heq]
  exact Finset.le_sup' (fun l => O.valuation (R.pad_with_one (R.constant_1 (p • Q)) l - R.e l)) (Finset.mem_univ l)

end integral_retraction_data_structure

theorem finite_strictly_decreasing_sequence_terminates {Γ : Type} [LinearOrder Γ] [Zero Γ] (V : ℕ → Γ) (A : Set Γ) (hA : A.Finite)
    (hmem : ∀ i, V i ≠ 0 → V i ∈ A) (h_frobenius_defect_eq : ∀ i, V i ≠ 0 → V (i + 1) < V i)
    (hz : ∀ i, V i = 0 → V (i + 1) = 0) : V hA.toFinset.card = 0 := by
  classical
  by_contra hK
  set K := hA.toFinset.card
  have kernel_nonzero : ∀ i ≤ K, V i ≠ 0 := by
    intro i hi h0
    apply hK
    have h : ∀ k, V (i + k) = 0 := fun k => by
      induction k with
      | zero => exact h0
      | succ k ih => exact hz _ ih
    simpa [Nat.add_sub_cancel' hi] using h (K - i)
  have hanti : ∀ i j, i < j → j ≤ K → V j < V i := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact lt_trans (h_frobenius_defect_eq j (kernel_nonzero j (by omega))) (ih h (by omega))
      · subst h; exact h_frobenius_defect_eq i (kernel_nonzero i (by omega))
  have hinj : Set.InjOn V (Finset.range (K + 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hij'
    rcases lt_or_gt_of_ne hij' with h | h
    · exact (hanti i j h (by omega)).ne hij.symm
    · exact (hanti j i h (by omega)).ne hij
  have hcard := Finset.card_le_card_of_injOn V (s := Finset.range (K + 1)) (t := hA.toFinset)
    (by intro i hi; exact hA.mem_toFinset.2 (hmem i (kernel_nonzero i (by simp at hi; omega)))) hinj
  simp only [Finset.card_range] at hcard
  omega

theorem integral_retraction_data_structure.inverse_bounded {S : number_field_setup} {O : ValuationSubring S.E} (R : integral_retraction_data_structure S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (h_selector_def : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_card_avoidance : fixed_value_set_finite O p I) : ∃ K : ℕ, ∀ (w : S.G.pointed_stalk_hom S.E) (a : ℕ), w ∈ R.G₀ → R.choice_admissibility w → p ^ a • w = 0 →
      (∀ τ ∈ I, S.base_tag_true τ w - w ∈ R.S₀) → (R.n * p ^ K) • w ∈ R.S₀ := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine ⟨h_card_avoidance.toFinset.card, ?_⟩
  intro w a hG hw hpa hτ
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_of_natural_number_le_one_valuation_subring_approximation_2 O t)) h_selector_def
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.pointed_stalk_hom S.E := fun i => p ^ i • w with h_ratio_quantity_eq
  have homogeneous_mul : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.choice_admissibility (X i) := fun i => (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ hw _).1
  have recursive_relation : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [h_ratio_quantity_eq, pow_succ, smul_smul, mul_comm]
  have h_var_index : ∀ i, ∀ τ ∈ I, S.base_tag_true τ (X i) - X i ∈ R.S₀ := fun i τ h_height_bound_15 => by
    simp only [h_ratio_quantity_eq, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ h_height_bound_15) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, h_ratio_quantity_eq]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.distance_p1X_2L (X i) with h_eval_3
  have hn : ∀ i, R.distance_p1X_2L (R.n • X i) = R.distance_p1X_2L (X i) := fun i => R.weight_invariant_under_periodic_scalar (hXs i) (homogeneous_mul i) hj (hper i)
  have reduce_polynomial_identity_to_S : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.weight_bound_for_n_scalar_p_multiple (hXs i) (homogeneous_mul i) p
    rw [← recursive_relation, hn (i + 1)] at h
    exact h
  have h_valuation_bound_5 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.bounded_by_size (hXs i) (homogeneous_mul i)) (hXs i).unit_valued_implies_size_lt_one
  have h_frobenius_defect_eq : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (reduce_polynomial_identity_to_S i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt h_selector_def (h_valuation_bound_5 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using reduce_polynomial_identity_to_S i) zero_le'
  have multi_index_state_construction : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have h_log_height_nonneg_4 : X i = 0 := by
      simp only [h_ratio_quantity_eq]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul, hpa,
        smul_zero]
    simp only [h_eval_3, h_log_height_nonneg_4, R.vandermonde_product_zero_is_zero]
  have val_p_ne_zero : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have ideal_restriction_norm_bound : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push_neg at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.weight_lower_bound_for_n_scalar_p_multiple (hXs (i + k)) (homogeneous_mul (i + k)) p (hn (i + k)) ih.2
        rw [← recursive_relation, hn (i + k + 1)] at hl
        refine ⟨fun norm_nonneg_z => ?_, lt_trans (h_frobenius_defect_eq _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (norm_nonneg_z ▸ hl) zero_le'
        rcases mul_eq_zero.1 this with h | h
        · exact val_p_ne_zero h
        · exact ih.1 h
    exact (key a).1 (multi_index_state_construction (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨ideal_restriction_norm_bound i h0, (h_valuation_bound_5 i).le, R.exists_invariant_element_with_given_valuation I hI (hXs i) (homogeneous_mul i) (h_var_index i)⟩
  have hK := finite_strictly_decreasing_sequence_terminates V _ h_card_avoidance hmem h_frobenius_defect_eq hz
  set K := h_card_avoidance.toFinset.card
  have hps := R.normalize_preserves_hypothesis_and_size (hXs K) (homogeneous_mul K)
  have h0 : R.constant_1 (X K) = 0 := filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.unit_valued_size_zero_implies_eq_zero _ hps.1 hK
  have h := (R.normalize_satisfies_conditions (hXs K) (homogeneous_mul K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end valuation_subring_approximation_4

open valuation_subring_approximation_4 in
theorem main_result_121 : valuation_subring_approximation_4 := by
  intro hComp trace_congruence h_comp_x h_nonvanishing_frame h_local_analytic_frac S K _ _ _ _ P hP
  classical
  obtain ⟨S₀, h_regulator_bound⟩ := hComp S (S.stabilizer_subgroup_transcendence_setup P) (trace_congruence S K P hP).1
  obtain ⟨G₀, hG₀⟩ := hComp S ⊤ fun _ _ => trivial
  obtain ⟨o, e, he, h_result_4⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative S.homogeneous (0 : S.G.pointed_stalk_hom S.E)
  obtain ⟨n, f, hn, hfe, hf⟩ := h_comp_x S K P hP S₀ G₀ h_regulator_bound hG₀ o e he h_result_4
  let B : Finset S.E := (Finset.univ.biUnion fun l => (f l).support.image (f l).coeff) ∪ Finset.univ.image e
  refine ⟨IntermediateField.adjoin S.k (B : Set S.E), insert ((n : S.E)⁻¹) B, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  intro O cone_satisfaction hT p hp h_selector_def I hI h_card_avoidance
  have hB : ∀ b ∈ B, b ∈ O := fun b hb => hT b (Finset.mem_insert_of_mem hb)
  have h_derivation_4 : ∀ l, e l ∈ O := fun l =>
    hB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))
  have hcoeff : ∀ l m, (f l).coeff m ∈ O := by
    intro l m
    by_cases hm : m ∈ (f l).support
    · exact hB _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact zero_mem O
  haveI := hG₀.2.1
  haveI := h_regulator_bound.2.1
  set norm_squared_bound := (G₀.addSubgroupOf ⊤).index
  set n₀ := (S₀.addSubgroupOf (S.stabilizer_subgroup_transcendence_setup P)).index
  have cont_diff_composed : norm_squared_bound ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hn₀ : n₀ ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have measurable_g : ∀ x, norm_squared_bound • x ∈ G₀ := fun x => by
    have h := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf ⊤) ⟨x, trivial⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have local_smoothness : ∀ x ∈ S.stabilizer_subgroup_transcendence_setup P, n₀ • x ∈ S₀ := fun x hx => by
    have h := AddSubgroup.nsmul_index_mem (S₀.addSubgroupOf (S.stabilizer_subgroup_transcendence_setup P)) ⟨x, hx⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have hle : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := h_regulator_bound.2.2.1 norm_squared_bound cont_diff_composed s hs
    exact measurable_g s'
  have hunit : O.valuation (n : S.E) = 1 := by
    haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
    have quadratic_form_real_part_nonnegativity : O.valuation (n : S.E) ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact_mod_cast hn
    have hinv : O.valuation ((n : S.E)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hT _ (Finset.mem_insert_self _ _))
    rw [map_inv₀] at hinv
    exact le_antisymm (valuation_of_natural_number_le_one_valuation_subring_approximation_2 O n) ((inv_le_one₀ (zero_lt_iff.2 quadratic_form_real_part_nonnegativity)).1 hinv)
  let C : filtration_data_structure_submodule_filtration_floor_decomposition S O :=
    { o, e, rename_to_expanded_vars_extension_existence_and_growth_bounds := he, compat_bound := h_result_4, integral := h_derivation_4, add := (h_local_analytic_frac S O cone_satisfaction).1 o e he h_result_4 h_derivation_4 }
  let R : integral_retraction_data_structure S O :=
    { C with n, f, S₀, G₀, n_ne_zero := hn, eval_f_eq_e := hfe, coeff_mem := hcoeff, le := hle, retract := hf }
  have hfix : ∀ τ ∈ I, ∀ b ∈ B, τ b = b := fun τ hτ b hb =>
    (mem_fixingSubgroup_iff _).1 (hI τ hτ).1 b (IntermediateField.subset_adjoin _ _ hb)
  have hI' : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    intro τ hτ
    refine ⟨fun l m => ?_, fun l => hfix τ hτ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))⟩
    by_cases hm : m ∈ (f l).support
    · exact hfix τ hτ _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · change τ ((f l).coeff m) = (f l).coeff m
      rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
  obtain ⟨algebraic_closure_zmod_p_probabilistic_independence_bounds_2, hK⟩ := R.inverse_bounded hunit p hp h_selector_def I hI' h_card_avoidance
  obtain ⟨H, H₁, -, hH₁, -⟩ := h_nonvanishing_frame S O cone_satisfaction
  refine ⟨n * p ^ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 * (n₀ * norm_squared_bound), mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero)) (mul_ne_zero hn₀ cont_diff_composed), ?_⟩
  intro u hu hcong h_bool_weight
  set w := (n₀ * norm_squared_bound) • u with hw
  have hwG : w ∈ G₀ := by
    rw [hw, show (n₀ * norm_squared_bound) • u = norm_squared_bound • n₀ • u by rw [smul_smul, Nat.mul_comm norm_squared_bound n₀]]
    exact measurable_g _
  have hus : R.choice_admissibility u := filtration_data_structure_submodule_filtration_floor_decomposition.torsion_element_is_unit_valued C hcong
  have hws : R.choice_admissibility w := (filtration_data_structure_submodule_filtration_floor_decomposition.choice_admissibility.le_integer_shift _ hus _).1
  have hm0 : addOrderOf u ≠ 0 := hu.addOrderOf_pos.ne'
  obtain ⟨a, m', product_rule_arg, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have hpa : p ^ a • w = 0 := by
    have hy : p ^ a • w ∈ H₁ := H₁.nsmul_mem (H₁.nsmul_mem ((hH₁ u).2 hcong) _) _
    have scalar_mul_zero : m' • p ^ a • w = 0 := by
      have h0 := addOrderOf_nsmul_eq_zero u
      rw [hm] at h0
      rw [hw, smul_smul, smul_smul, show m' * p ^ a * (n₀ * norm_squared_bound) = (n₀ * norm_squared_bound) * (p ^ a * m') by ring, ← smul_smul,
        h0, smul_zero]
    exact (h_local_analytic_frac S O cone_satisfaction).2 _ m' ((hH₁ _).1 hy) (valuation_of_coprime_natural_number_is_one O hp h_selector_def product_rule_arg) scalar_mul_zero
  have h_w_lt_tau : ∀ τ ∈ I, S.base_tag_true τ w - w ∈ S₀ := fun τ hτ => by
    rw [hw, show (n₀ * norm_squared_bound) • u = norm_squared_bound • n₀ • u by rw [smul_smul, Nat.mul_comm norm_squared_bound n₀], map_nsmul, map_nsmul,
      ← nsmul_sub, ← nsmul_sub]
    exact S₀.nsmul_mem (local_smoothness _ (h_bool_weight τ hτ)) _
  have h := hK w a hwG hws hpa h_w_lt_tau
  rw [show n * p ^ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 * (n₀ * norm_squared_bound) = (n * p ^ algebraic_closure_zmod_p_probabilistic_independence_bounds_2) * (n₀ * norm_squared_bound) from rfl, ← smul_smul]
  exact h_regulator_bound.1 h

end valuation_height_bounds_4.derivation_height_main
