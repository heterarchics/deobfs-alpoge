module
public import Proofs.projective_aeval_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial

namespace fin_embedding_partition_and_solution_construction
variable {k : Type} [Field k] {t : ℕ}

def upper_embedding (i : Fin t) : Fin (t + t + 1) := (Fin.castAdd t i).succ

def lower_embedding (i : Fin t) : Fin (t + t + 1) := (Fin.natAdd t i).succ

theorem fin_trichotomy_partition (l : Fin (t + t + 1)) : l = 0 ∨ (∃ i, l = upper_embedding i) ∨ ∃ i, l = lower_embedding i := by
  induction l using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j =>
    induction j using Fin.addCases with
    | left i => exact Or.inr (Or.inl ⟨i, rfl⟩)
    | right i => exact Or.inr (Or.inr ⟨i, rfl⟩)

@[simp] theorem upper_embedding_ne_zero (i : Fin t) : upper_embedding i ≠ 0 := Fin.succ_ne_zero _
@[simp] theorem lower_embedding_ne_zero (i : Fin t) : lower_embedding i ≠ 0 := Fin.succ_ne_zero _

theorem fin_function_equality_by_cases {α : Type} {f g : Fin (t + t + 1) → α} (h0 : f 0 = g 0) (hu : ∀ i, f (upper_embedding i) = g (upper_embedding i))
    (boolean_component_weight : ∀ i, f (lower_embedding i) = g (lower_embedding i)) : f = g := by
  funext l
  rcases fin_trichotomy_partition l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [h0, hu i, boolean_component_weight i]

def pad_with_one {L : Type} [Field L] (w : Fin t → Lˣ) : Fin (t + t + 1) → L :=
  Fin.cons 1 (Fin.append (fun i => (w i : L)) fun i => ((w i)⁻¹ : Lˣ))

section coords
variable {L : Type} [Field L] (w : Fin t → Lˣ)
@[simp] theorem coordinate_of_zero : pad_with_one w 0 = 1 := rfl
@[simp] theorem cons_one_append_at_upper (i : Fin t) : pad_with_one w (upper_embedding i) = w i := by
  simp [pad_with_one, upper_embedding]
@[simp] theorem w_of_eq_inv (i : Fin t) : pad_with_one w (lower_embedding i) = ((w i : L))⁻¹ := by
  simp only [pad_with_one, lower_embedding, Fin.cons_succ, Fin.append_right, Units.val_inv_eq_inv_val]
end coords

def swap : Fin (t + t + 1) → Fin (t + t + 1) :=
  Fin.cons (0 : Fin (t + t + 1)) (Fin.append (fun i => lower_embedding i) fun i => upper_embedding i : Fin (t + t) → Fin (t + t + 1))

@[simp] theorem swap_zero_x : swap (0 : Fin (t + t + 1)) = 0 := rfl
@[simp] theorem swap_of_fin_embedding_partition_and_solution_construction_2 (i : Fin t) : swap (upper_embedding i) = lower_embedding i := by simp [swap, upper_embedding]
@[simp] theorem swap_of_fin_embedding_partition_and_solution_construction_3 (i : Fin t) : swap (lower_embedding i) = upper_embedding i := by
  simp only [swap, lower_embedding, Fin.cons_succ, Fin.append_right]

variable (k t)

def equations : Fin t → MvPolynomial (Fin (t + t + 1)) k :=
  fun i => X (upper_embedding i) * X (lower_embedding i) - X 0 ^ 2

theorem equations_satisfy_condition : aeval_scaling_coefficients (equations k t) := fun _ =>
  ⟨2, ((isHomogeneous_X k _).mul (isHomogeneous_X k _)).sub ((isHomogeneous_X k _).pow 2)⟩

def nonzero_index_set (b : Fin (t + t + 1)) : Finset (Fin (t + t + 1)) := if b = 0 then ∅ else Finset.univ

def coeff (a : Fin t) (b l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1)) k :=
  if l = upper_embedding a then (if b = 0 then X (lower_embedding a) else X b) else if l = 0 then -X b else 0

variable {k t}

theorem nonzero_index_set_empty_iff {b : Fin (t + t + 1)} : nonzero_index_set t b = ∅ ↔ b = 0 := by
  unfold nonzero_index_set
  split_ifs with h
  · simp [h]
  · exact ⟨fun h' => absurd h' Finset.univ_nonempty.ne_empty, fun h' => absurd h' h⟩

theorem nonzero_index_set_condition {L : Type} [Field L] {x : Fin (t + t + 1) → L} : has_empty_index (nonzero_index_set t) x ↔ x 0 ≠ 0 := by
  refine ⟨fun ⟨o, ho, h⟩ => ?_, fun h => ⟨0, nonzero_index_set_empty_iff.2 rfl, h⟩⟩
  rwa [nonzero_index_set_empty_iff.1 ho] at h

section values
variable {L : Type} [Field L] [Algebra k L] {x : Fin (t + t + 1) → L}

theorem aeval_equations (i : Fin t) :
    aeval x (equations k t i) = x (upper_embedding i) * x (lower_embedding i) - x 0 ^ 2 := by
  simp [equations]

theorem all_nonzero_if_eqs_zero (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (l : Fin (t + t + 1)) : x l ≠ 0 := by
  rcases fin_trichotomy_partition l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h0
  · intro h
    have := hx i
    rw [aeval_equations, h, zero_mul, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro h
    have := hx i
    rw [aeval_equations, h, mul_zero, zero_sub, neg_eq_zero] at this
    exact h0 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem coeff_directional_derivative (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 ≠ 0) (a : Fin t) (b : Fin (t + t + 1))
    (hb : x b ≠ 0) (y : Fin (t + t + 1) → L) :
    ratio_expression 1 (coeff k t a b) (nonzero_index_set t b) b x y = y (upper_embedding a) / x (upper_embedding a) - y 0 / x 0 := by
  have hu := all_nonzero_if_eqs_zero hx h0 (upper_embedding a)
  have he := hx a
  rw [aeval_equations] at he
  have hu0 : (0 : Fin (t + t + 1)) ≠ upper_embedding a := (upper_embedding_ne_zero a).symm
  unfold ratio_expression
  rw [Fintype.sum_eq_add (upper_embedding a) 0 (upper_embedding_ne_zero a) fun l hl => by simp [coeff, hl.1, hl.2]]
  by_cases corollary_Q : b = 0
  · subst corollary_Q
    simp only [coeff, if_true, nonzero_index_set, Finset.notMem_empty, if_false, hu0, aeval_X, map_neg]
    have boolean_component_weight : x (lower_embedding a) = x 0 ^ 2 / x (upper_embedding a) := by
      rw [eq_div_iff hu]
      linear_combination he
    rw [boolean_component_weight]
    field_simp
    ring
  · simp only [coeff, corollary_Q, hu0, if_true, if_false, nonzero_index_set, Finset.mem_univ, aeval_X, map_neg]
    field_simp
    ring

end values

variable (k t) in
abbrev triple_from_pair : gluing_data_structure_derivation_height_main (equations k t) where
  M := 1
  g := t
  c := coeff k t
  Λ := nonzero_index_set t
  homogeneous a b l := by
    unfold coeff
    split_ifs
    exacts [isHomogeneous_X k _, isHomogeneous_X k _, (isHomogeneous_X k _).neg, isHomogeneous_zero _ _ _]
  unit _ _ _ x hx hi _ _ l _ := all_nonzero_if_eqs_zero hx (nonzero_index_set_condition.1 hi) l
  kind_one_indicator _ _ _ x hx hi a b hb := by
    have h0 := nonzero_index_set_condition.1 hi
    rw [coeff_directional_derivative hx h0 a b hb, div_self (all_nonzero_if_eqs_zero hx h0 _), div_self h0, sub_self]
  glue _ _ _ x y hxy hi a b b' hb hb' := by
    have hx : ∀ i, aeval x (equations k t i) = 0 := fun i => (hxy.2 i).1
    have h0 := nonzero_index_set_condition.1 hi
    rw [coeff_directional_derivative hx h0 a b hb, coeff_directional_derivative hx h0 a b' hb']


section points
variable {L : Type} [Field L] [Algebra k L]

theorem aeval_equations_at_unit_vector (w : Fin t → Lˣ) (i : Fin t) : aeval (pad_with_one w) (equations k t i) = 0 := by
  simp [aeval_equations]

theorem solution_from_equations {x : Fin (t + t + 1) → L} (hx : ∀ i, aeval x (equations k t i) = 0) (h0 : x 0 = 1) :
    ∃ w : Fin t → Lˣ, x = pad_with_one w := by
  have kernel_nonzero := all_nonzero_if_eqs_zero hx (by rw [h0]; exact one_ne_zero)
  refine ⟨fun i => Units.mk0 _ (kernel_nonzero (upper_embedding i)), fin_function_equality_by_cases (by simp [h0]) (fun i => by simp) fun i => ?_⟩
  have := hx i
  rw [aeval_equations, h0, one_pow, sub_eq_zero] at this
  rw [w_of_eq_inv, Units.val_mk0]
  exact eq_inv_of_mul_eq_one_right this

theorem injective_fin_embedding_partition_and_solution_construction : Function.Injective (pad_with_one (t := t) (L := L)) := fun w w' h =>
  funext fun i => Units.ext (by simpa using congrFun h (upper_embedding i))

theorem solution_set_characterization {o : Fin (t + t + 1)} {x : Fin (t + t + 1) → L} :
    (triple_from_pair k t).base_point_condition o x ↔ o = 0 ∧ x 0 = 1 ∧ ∀ i, aeval x (equations k t i) = 0 := by
  refine ⟨fun ⟨ho, h1, h2⟩ => ?_, ?_⟩
  · obtain rfl := nonzero_index_set_empty_iff.1 ho
    exact ⟨rfl, h1, h2⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨nonzero_index_set_empty_iff.2 rfl, h1, h2⟩

variable (k) in
theorem exists_solution_for_unit_function (w : Fin t → Lˣ) : ∃ P : (triple_from_pair k t).pointed_stalk_hom L, P.compatibility_condition_extension_data_boundedness (pad_with_one w) :=
  gluing_data_structure_derivation_height_main.pointed_stalk_hom.common_zero_gives_projective_point (equations_satisfy_condition k t) (aeval_equations_at_unit_vector w) (nonzero_index_set_condition.2 (by simp))

variable (k) in
def topointed_stalk_hom (w : Fin t → Lˣ) : (triple_from_pair k t).pointed_stalk_hom L := (exists_solution_for_unit_function k w).choose

variable (k) in
theorem to_solution_satisfies (w : Fin t → Lˣ) : (topointed_stalk_hom k w).compatibility_condition_extension_data_boundedness (pad_with_one w) := (exists_solution_for_unit_function k w).choose_spec

theorem solution_uniqueness_fin_embedding_partition_and_solution_construction {P : (triple_from_pair k t).pointed_stalk_hom L} {w : Fin t → Lˣ} {x : Fin (t + t + 1) → L}
    (hw : P.compatibility_condition_extension_data_boundedness (pad_with_one w)) (hx : P.compatibility_condition_extension_data_boundedness x) (h0 : x 0 = 1) : x = pad_with_one w := by
  obtain ⟨c, -, rfl⟩ := hw.kernel_eq_image_pi_smul hx
  have hc : c = 1 := by simpa using h0
  simp [hc]

variable (k) in
theorem to_solution_bijective : Function.Bijective (topointed_stalk_hom k (t := t) (L := L)) := by
  refine ⟨fun w w' h => ?_, fun P => ?_⟩
  · have h' : (topointed_stalk_hom k w).compatibility_condition_extension_data_boundedness (pad_with_one w') := by rw [h]; exact to_solution_satisfies k w'
    exact (injective_fin_embedding_partition_and_solution_construction (solution_uniqueness_fin_embedding_partition_and_solution_construction (to_solution_satisfies                      k w) h' (by simp))).symm
  · obtain ⟨o, x, hx, hP⟩ := gluing_data_structure_derivation_height_main.pointed_stalk_hom.projective_point_has_nonvanishing_representative (equations_satisfy_condition k t) P
    obtain ⟨rfl, h0, he⟩ := solution_set_characterization.1 hx
    obtain ⟨w, rfl⟩ := solution_from_equations he h0
    exact ⟨w, (to_solution_satisfies k w).ext hP⟩

variable (k L) in
def predicate_equiv : (triple_from_pair k t).pointed_stalk_hom L ≃ Additive (Fin t → Lˣ) :=
  (Equiv.ofBijective _ (to_solution_bijective k)).symm.trans Additive.ofMul

theorem solution_equiv_symm_eq_to_solution (w : Fin t → Lˣ) : (predicate_equiv k L).symm (.ofMul w) = topointed_stalk_hom k w := rfl

theorem solution_satisfies (P : (triple_from_pair k t).pointed_stalk_hom L) : P.compatibility_condition_extension_data_boundedness (pad_with_one (Additive.toMul (predicate_equiv k L P))) := by
  have h := to_solution_satisfies k (Additive.toMul (predicate_equiv k L P))
  rwa [← solution_equiv_symm_eq_to_solution, ofMul_toMul, Equiv.symm_apply_apply] at h

theorem solution_equiv_iff {P : (triple_from_pair k t).pointed_stalk_hom L} {w : Fin t → Lˣ} :
    predicate_equiv k L P = .ofMul w ↔ P.compatibility_condition_extension_data_boundedness (pad_with_one w) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h] using solution_satisfies P
  · rw [Equiv.apply_eq_iff_eq_symm_apply, solution_equiv_symm_eq_to_solution]
    exact ((to_solution_satisfies k w).ext h).symm

variable (k L) in
def solution_add_comm_group : AddCommGroup ((triple_from_pair k t).pointed_stalk_hom L) := (predicate_equiv k L).addCommGroup

theorem mul_swap_fin_embedding_partition_and_solution_construction (w w' : Fin t → Lˣ) : (fun l => pad_with_one w l * pad_with_one w' (swap l)) = pad_with_one (w / w') :=
  fin_function_equality_by_cases (by simp) (fun i => by simp [div_eq_mul_inv]) fun i => by simp [div_eq_mul_inv, mul_comm]

theorem derivation_on_solution (w : Fin t → Lˣ) (a : Fin t) (D : Derivation k L L) :
    (triple_from_pair k t).gen_element_of_index_schanuel_main_existence a 0 (pad_with_one w) D = (w a : L)⁻¹ * D (w a) := by
  have hu0 : (0 : Fin (t + t + 1)) ≠ upper_embedding a := (upper_embedding_ne_zero a).symm
  show ∑ l, aeval (pad_with_one w) (coeff k t a 0 l) * D (pad_with_one w l) = _
  rw [Fintype.sum_eq_add (upper_embedding a) 0 (upper_embedding_ne_zero a) fun l hl => by simp [coeff, hl.1, hl.2]]
  simp [coeff, hu0]

theorem derivation_quotient_rule_homogeneous_aeval_and_localization (D : Derivation k L L) {p q : L} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p / q)⁻¹ * D (p / q) = p⁻¹ * D p - q⁻¹ * D q := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

end points

variable (k t) in
def cross_variable_law (_ : Fin 1) (l : Fin (t + t + 1)) : MvPolynomial (Fin (t + t + 1) ⊕ Fin (t + t + 1)) k :=
  X (Sum.inl l) * X (Sum.inr (swap l))

variable (k t) in
def group_structure_instance : (triple_from_pair k t).group_structure_data where
  group L _ _ := solution_add_comm_group k L
  n := 1
  law := cross_variable_law k t
  complete L _ _ P Q x y hP hQ := by
    refine ⟨0, 0, ?_⟩
    simp only [cross_variable_law, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, swap_zero_x]
    exact mul_ne_zero (nonzero_index_set_condition.1 hP.representative_satisfies_nonvanishing_condition) (nonzero_index_set_condition.1 hQ.representative_satisfies_nonvanishing_condition)
  sound L _ _ P Q x y hP hQ j _ _ := by
    obtain ⟨c, hc, rfl⟩ := (solution_satisfies P).kernel_eq_image_pi_smul hP
    obtain ⟨d, hd, rfl⟩ := (solution_satisfies Q).kernel_eq_image_pi_smul hQ
    have h : (fun l => aeval (Sum.elim (c • pad_with_one (Additive.toMul (predicate_equiv k L P)))
        (d • pad_with_one (Additive.toMul (predicate_equiv k L Q)))) (cross_variable_law k t j l)) =
        (c * d) • pad_with_one (Additive.toMul (predicate_equiv k L P) / Additive.toMul (predicate_equiv k L Q)) := by
      rw [← mul_swap_fin_embedding_partition_and_solution_construction]
      funext l
      simp only [cross_variable_law, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h]
    exact (to_solution_satisfies k _).smul (mul_ne_zero hc hd)
  invariant L _ _ P Q x y z o o' h_compat_residue hP hQ hz hx hy coeff_complex_height_bound a D := by
    obtain ⟨rfl, hx0, -⟩ := solution_set_characterization.1 hx
    obtain ⟨rfl, hy0, -⟩ := solution_set_characterization.1 hy
    obtain ⟨rfl, norm_nonneg_z, -⟩ := solution_set_characterization.1 coeff_complex_height_bound
    have hR : ((solution_add_comm_group k L).sub P Q).compatibility_condition_extension_data_boundedness
        (pad_with_one (Additive.toMul (predicate_equiv k L P) / Additive.toMul (predicate_equiv k L Q))) := to_solution_satisfies k _
    rw [solution_uniqueness_fin_embedding_partition_and_solution_construction (solution_satisfies P) hP hx0, solution_uniqueness_fin_embedding_partition_and_solution_construction (solution_satisfies Q) hQ hy0,
      solution_uniqueness_fin_embedding_partition_and_solution_construction hR hz norm_nonneg_z]
    rw [derivation_on_solution, derivation_on_solution, derivation_on_solution]
    simp only [Pi.div_apply, Units.val_div_eq_div_val]
    exact derivation_quotient_rule_homogeneous_aeval_and_localization D (Units.ne_zero _) (Units.ne_zero _)

theorem group_structure_exists : (triple_from_pair k t).derivation_vanishing_property_good_points_derivations := by
  intro L _ _ o x hx D hD l
  obtain ⟨rfl, h0, he⟩ := solution_set_characterization.1 hx
  obtain ⟨w, rfl⟩ := solution_from_equations he h0
  have hu : ∀ i, D (w i : L) = 0 := fun i => by
    have h := hD i
    rw [derivation_on_solution] at h
    simpa using h
  rcases fin_trichotomy_partition l with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp
  · simp [hu]
  · simp [Derivation.leibniz_inv, hu]

theorem group_structure_is_finite : (triple_from_pair k t).ring_like_structure_on_relation := by
  intro L _ _ o x hx a D D'
  obtain ⟨rfl, h0, he⟩ := solution_set_characterization.1 hx
  obtain ⟨w, rfl⟩ := solution_from_equations he h0
  simp only [derivation_on_solution, Derivation.leibniz, Derivation.leibniz_inv, Derivation.commutator_apply, smul_eq_mul]
  ring

end fin_embedding_partition_and_solution_construction

open fin_embedding_partition_and_solution_construction in
theorem main_existence_theorem_derivation_height_main (k : Type) [Field k] (t : ℕ) :
    ∃ G : (triple_from_pair k t).group_structure_data, (triple_from_pair k t).derivation_vanishing_property_good_points_derivations ∧ (triple_from_pair k t).ring_like_structure_on_relation ∧
      ∀ (L : Type) [Field L] [Algebra k L], ∃ e : G.pointed_stalk_hom L ≃+ Additive (Fin t → Lˣ),
        ∀ P w, e P = .ofMul w ↔ P.compatibility_condition_extension_data_boundedness (pad_with_one w) := by
  refine ⟨group_structure_instance k t, group_structure_exists, group_structure_is_finite, fun L _ _ => ⟨{ predicate_equiv k L with map_add' := ?_ },
    fun P w => solution_equiv_iff⟩⟩
  intro P Q
  exact (predicate_equiv k L).apply_symm_apply _

end valuation_height_bounds_4.derivation_height_main
