import Proofs.quadratic_form_auxiliary_data
import Proofs.galois_stabilizer_godel

namespace matrix_quadratic_forms_2

open Matrix Submodule number_field_discriminant_height_bounds.prime_ideal_containment_set number_field_discriminant_height_bounds.recursively_enumerable_predicates_2

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem span_orthogonal_complement_characterization {w : ι → F} : w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h => by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

theorem submodule_matrix_decomposition [DecidableEq ι] {W : Submodule F (ι → F)} : (∀ v, (∀ r ∈ R, v ⬝ᵥ r = 0) → v ∈ W) ↔
    ∃ P : Matrix ι ι F, ∀ i, P i ∈ span F R ∧ (fun j => (if j = i then 1 else 0) - P j i) ∈ W := by
  refine ⟨fun h => ?_, fun ⟨P, h⟩ v k => ?_⟩
  · let U : Submodule F (ι → F) := ⨅ r ∈ R, LinearMap.ker (dotProductBilin F F r)
    have mem (v) : v ∈ U ↔ ∀ r ∈ R, v ⬝ᵥ r = 0 := by simp [U, dotProduct_comm v]
    obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    refine ⟨1 - LinearMap.toMatrix' (U.subtype ∘ₗ π), fun i => ⟨span_orthogonal_complement_characterization.2 fun d k => ?_, ?_⟩⟩
    · have := congrArg (·.1 i) (LinearMap.congr_fun hπ ⟨d, (mem d).2 k⟩)
      rw [dotProduct_comm]
      change ((1 - LinearMap.toMatrix' (U.subtype ∘ₗ π)) *ᵥ d) i = 0
      rw [sub_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
      exact sub_eq_zero.2 this.symm
    · convert h _ ((mem _).1 (π (Pi.single i 1)).2) using 2 with j
      simp [Matrix.one_apply]
  · convert W.sum_mem fun i (_ : i ∈ Finset.univ) => W.smul_mem (v i) (h i).2 using 1
    funext j
    have := span_orthogonal_complement_characterization.1 (h j).1 v k
    simp only [dotProduct] at this
    simp [mul_sub, this]

end

open galois_stabilizer_spec

theorem list_to_finvec_roundtrip {t : ℕ} (v : Fin t → algebraic_closure_Q_galois_stabilizer_arithmetic) : list_get_default t (List.ofFn v) = v := funext fun i => by simp [list_get_default]

theorem list_map_to_finvec {t : ℕ} (f : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic) : list_get_default t ((List.range t).map f) = fun i : Fin t => f i :=
  funext fun i => by simp [list_get_default]

theorem dot_product_via_list_getd (t : ℕ) (a b : List algebraic_closure_Q_galois_stabilizer_arithmetic) :
    list_get_default t a ⬝ᵥ list_get_default t b = ((List.range t).map fun i => a.getD i 0 * b.getD i 0).sum :=
  Fin.sum_univ_eq_sum_range (fun i => a.getD i 0 * b.getD i 0) t

theorem universal_quantifier_list_finvec_equiv {t : ℕ} {p : (Fin t → algebraic_closure_Q_galois_stabilizer_arithmetic) → Prop} : (∀ v, p v) ↔ ∀ v, p (list_get_default t v) :=
  ⟨fun h _ => h _, fun h v => list_to_finvec_roundtrip v ▸ h _⟩

theorem span_membership_via_coefficient_lists {t : ℕ} {w : List algebraic_closure_Q_galois_stabilizer_arithmetic} {R : List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} :
    list_get_default t w ∈ span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default t '' {r | r ∈ R}) ↔ ∃ c : List (algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic), (∀ x ∈ c, x.2 ∈ R) ∧
      ∀ i ∈ List.range t, w.getD i 0 = (c.map fun x => x.1 * x.2.getD i 0).sum := by
  refine ⟨fun h => ?_, fun ⟨c, h, e⟩ => ?_⟩
  · obtain ⟨n, a, r, e⟩ := mem_span_set'.1 h
    choose s hs e_operator_linear_combination using fun j => (r j).2
    refine ⟨List.ofFn fun j => (a j, s j), List.forall_mem_ofFn_iff.2 hs, fun i hi => ?_⟩
    simpa [← e_operator_linear_combination, list_get_default, List.sum_ofFn] using (congrFun e ⟨i, List.mem_range.1 hi⟩).symm
  · convert list_sum_mem (l := c.map fun x => x.1 • list_get_default t x.2) (List.forall_mem_map.2 fun x hx =>
      (span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default t '' {r | r ∈ R})).smul_mem _ (subset_span ⟨_, h x hx, rfl⟩)) using 1
    funext i
    simpa [list_get_default, Pi.list_sum_apply, Function.comp_def] using e i (List.mem_range.2 i.2)

theorem orthogonal_complement_span_duality {t : ℕ} {R S : List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} :
    (∀ v, (∀ r ∈ R, v ⬝ᵥ list_get_default t r = 0) ↔ v ∈ span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default t '' {r | r ∈ S})) ↔ ∃ P : List (List algebraic_closure_Q_galois_stabilizer_arithmetic),
      (∀ i ∈ List.range t, list_get_default t (P.getD i []) ∈ span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default t '' {r | r ∈ R}) ∧
        list_get_default t ((List.range t).map fun j => (if j = i then 1 else 0) - (P.getD j []).getD i 0) ∈
          span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default t '' {r | r ∈ S})) ∧ ∀ r ∈ R, ∀ s ∈ S, list_get_default t r ⬝ᵥ list_get_default t s = 0 := by
  have k := submodule_matrix_decomposition (R := list_get_default t '' {r | r ∈ R}) (W := span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default t '' {r | r ∈ S}))
  simp only [list_map_to_finvec, List.mem_range]
  refine ⟨fun h => ?_, fun ⟨P, h, h'⟩ v => ⟨fun o => k.2 ⟨fun i => list_get_default t (P.getD i []), fun i =>
    ⟨(h i i.2).1, ?_⟩⟩ v (Set.forall_mem_image.2 o), fun o r hr => (dotProduct_comm _ _).trans
      (span_orthogonal_complement_characterization.1 o _ (Set.forall_mem_image.2 (h' r hr)))⟩⟩
  · obtain ⟨P, hP⟩ := k.1 fun v o => (h v).1 fun r hr => o _ ⟨r, hr, rfl⟩
    refine ⟨List.ofFn fun i => List.ofFn (P i), fun i hi => ⟨?_, ?_⟩, fun r hr s hs =>
      (dotProduct_comm _ _).trans ((h _).2 (subset_span ⟨s, hs, rfl⟩) r hr)⟩
    · simpa [hi, list_to_finvec_roundtrip] using (hP ⟨i, hi⟩).1
    · simpa [hi, Fin.ext_iff] using (hP ⟨i, hi⟩).2
  · simp only [Fin.ext_iff]
    exact (h i i.2).2

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring]

theorem computable_pred_span_membership : ComputablePred fun x : ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) =>
    list_get_default x.1 x.2.1 ∈ span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × List (algebraic_closure_Q_galois_stabilizer_arithmetic × List algebraic_closure_Q_galois_stabilizer_arithmetic) => (∀ x ∈ y.2, x.2 ∈ y.1.2.2) ∧
      ∀ i ∈ List.range y.1.1, y.1.2.1.getD i 0 = (y.2.map fun x => x.1 * x.2.getD i 0).sum := by h_aux_7
  have no : ComputablePred fun y : (ℕ × List algebraic_closure_Q_galois_stabilizer_arithmetic × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × List algebraic_closure_Q_galois_stabilizer_arithmetic => ¬ ((∀ r ∈ y.1.2.2,
      list_get_default y.1.1 y.2 ⬝ᵥ list_get_default y.1.1 r = 0) → list_get_default y.1.1 y.2 ⬝ᵥ list_get_default y.1.1 y.1.2.1 = 0) := by
    simp only [dot_product_via_list_getd]
    h_aux_7
  refine ComputablePred.computable_iff_re_compl_re'.2
    ⟨(exists_computable_B_is_repred yes).of_eq fun x => (span_membership_via_coefficient_lists (t := x.1) (w := x.2.1) (R := x.2.2)).symm,
      (exists_computable_B_is_repred no).of_eq fun x => ?_⟩
  rw [span_orthogonal_complement_characterization, universal_quantifier_list_finvec_equiv, not_forall]
  simp only [Set.forall_mem_image]
  rfl

theorem computable_pred_span_membership_parametric {A : Type} [Primcodable A] {t : A → ℕ} {w : A → List algebraic_closure_Q_galois_stabilizer_arithmetic} {R : A → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)}
    (ht : Computable t) (hw : Computable w) (hR : Computable R) :
    ComputablePred fun a => list_get_default (t a) (w a) ∈ span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default (t a) '' {r | r ∈ R a}) :=
  (computable_pred_comp_computable_function_closure_5 computable_pred_span_membership (ht.pair (hw.pair hR)) :)

theorem computable_span_membership_iff : ComputablePred fun x : ℕ × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) => ∀ v : Fin x.1 → algebraic_closure_Q_galois_stabilizer_arithmetic,
    (∀ r ∈ x.2.1, v ⬝ᵥ list_get_default x.1 r = 0) ↔ v ∈ span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) =>
      (∀ i ∈ List.range y.1.1, list_get_default y.1.1 (y.2.getD i []) ∈ span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default y.1.1 '' {r | r ∈ y.1.2.1}) ∧
        list_get_default y.1.1 ((List.range y.1.1).map fun j => (if j = i then 1 else 0) - (y.2.getD j []).getD i 0) ∈
          span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default y.1.1 '' {r | r ∈ y.1.2.2})) ∧
        ∀ r ∈ y.1.2.1, ∀ s ∈ y.1.2.2, list_get_default y.1.1 r ⬝ᵥ list_get_default y.1.1 s = 0 := by
    refine computable_pred_and_computable_function_closure_5 (computable_pred_forall_mem_list_computable_function_closure_5 ?_ (by fun_prop)) (by simp only [dot_product_via_list_getd]; h_aux_7)
    refine computable_pred_and_computable_function_closure_5 (computable_pred_span_membership_parametric (by fun_prop) (by fun_prop) (by fun_prop))
      (computable_pred_span_membership_parametric (by fun_prop) ?_ (by fun_prop))
    refine number_field_discriminant_height_bounds.prime_ideal_containment_set.map (by fun_prop) ?_
    exact computable_sub_computable_function_closure_5_4 (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_if_computable_function_closure_5 (by h_aux_7) (.const 1) (.const 0)) (by fun_prop)
  have no : ComputablePred fun y : (ℕ × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) × List (List algebraic_closure_Q_galois_stabilizer_arithmetic)) × List algebraic_closure_Q_galois_stabilizer_arithmetic => ¬ ((∀ r ∈ y.1.2.1,
      list_get_default y.1.1 y.2 ⬝ᵥ list_get_default y.1.1 r = 0) ↔ list_get_default y.1.1 y.2 ∈ span algebraic_closure_Q_galois_stabilizer_arithmetic (list_get_default y.1.1 '' {r | r ∈ y.1.2.2})) :=
    (computable_pred_iff_computable_function_closure_5 (by simp only [dot_product_via_list_getd]; h_aux_7) (computable_pred_span_membership_parametric (by fun_prop) .snd (by fun_prop))).not
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨(exists_computable_B_is_repred yes).of_eq fun x =>
    (orthogonal_complement_span_duality (t := x.1) (R := x.2.1) (S := x.2.2)).symm,
    (exists_computable_B_is_repred no).of_eq fun x => by rw [universal_quantifier_list_finvec_equiv, not_forall]⟩

end matrix_quadratic_forms_2
