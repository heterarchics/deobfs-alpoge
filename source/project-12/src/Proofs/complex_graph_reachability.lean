import Proofs.valuation_weight_residue

noncomputable section
namespace bounded_height_framework.valuation_derivation_core.galois_orbit_finiteness_3
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem equiv_preserves_membership_complex_graph_reachability {t : F} {w v : Valuation F Γ} (hw : w ∈ height_bound_system K t) (h : v.IsEquiv w) : v ∈ height_bound_system K t := by
  refine ⟨fun c c' => (h _ _).trans (hw.1 c c'), fun P => ?_⟩
  have hle : ∀ n ∈ P.support, v (ι (P.coeff n)) ≤ v (Polynomial.aeval t P) := fun n hn =>
    (h _ _).2 ((hw.2 P).symm ▸ Finset.le_sup (f := fun n => w (ι (P.coeff n))) hn)
  refine le_antisymm ?_ (Finset.sup_le hle)
  rcases P.support.eq_empty_or_nonempty with e | ne
  · rw [Polynomial.support_eq_empty.1 e]; simp
  · obtain ⟨n, hn, e⟩ := Finset.exists_mem_eq_sup _ ne fun n => w (ι (P.coeff n))
    have : v (Polynomial.aeval t P) = v (ι (P.coeff n)) := by
      have e' : w (Polynomial.aeval t P) = w (ι (P.coeff n)) := (hw.2 P).trans e
      exact le_antisymm ((h _ _).2 e'.le) ((h _ _).2 e'.ge)
    rw [this]; exact Finset.le_sup (f := fun n => v (ι (P.coeff n))) hn

variable {D : Derivation K F F} {base : Set F} {closure_set : (F → F) → Set F}

def valuation_in_pred (C : Complex 2 K F D base closure_set) (t : F) (x : C.V) : Prop := (C.S x).base_valuation ∈ height_bound_system K t

inductive complex_graph_edges (C : Complex 2 K F D base closure_set) (t : F) : (Σ x, (C.S x).Dir) → (Σ x, (C.S x).Dir) → Prop
  | edge {e e'} : C.Edge e e' → complex_graph_edges C t e e'
  | good_tuple_drop {z : C.V} (d d' : (C.S z).Dir) : ¬ valuation_in_pred C t z → complex_graph_edges C t ⟨z, d⟩ ⟨z, d'⟩

variable (C : Complex 2 K F D base closure_set) (t : F)

def adjacent_pair_relation (e e' : Σ x : {x // valuation_in_pred C t x}, (C.S x.1).Dir) : Prop :=
  Relation.TransGen (complex_graph_edges C t) ⟨e.1.1, e.2⟩ ⟨e'.1.1, e'.2⟩

theorem edge_reachability_symmetric {x y : C.V} (h : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y) :
    Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨d, d', e⟩ := hab
    exact (Relation.ReflTransGen.single ⟨d', d, C.symm _ _ e⟩).trans ih

theorem edge_reachability_total (x y : C.V) : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y :=
  (edge_reachability_symmetric C (C.conn x)).trans (C.conn y)

theorem reachability_decomposition (x0 : {x // valuation_in_pred C t x}) (z : C.V)
    (hz : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x0.1 z) :
    (∃ h : valuation_in_pred C t z, Relation.ReflTransGen (fun y z => ∃ d d', adjacent_pair_relation C t ⟨y, d⟩ ⟨z, d'⟩) x0 ⟨z, h⟩) ∨
    (¬ valuation_in_pred C t z ∧ ∃ v : {x // valuation_in_pred C t x}, Relation.ReflTransGen (fun y z => ∃ d d', adjacent_pair_relation C t ⟨y, d⟩ ⟨z, d'⟩) x0 v ∧
      ∃ monomial_weight, ∀ d, Relation.TransGen (complex_graph_edges C t) ⟨v.1, monomial_weight⟩ ⟨z, d⟩) := by
  induction hz with
  | refl => exact Or.inl ⟨x0.2, Relation.ReflTransGen.refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨e1, e2, he⟩ := hyz
    rcases ih with ⟨hy, r⟩ | ⟨hy, v, r, monomial_weight, p⟩
    · by_cases hz : valuation_in_pred C t z
      · exact Or.inl ⟨hz, r.tail ⟨e1, e2, Relation.TransGen.single (complex_graph_edges.edge he)⟩⟩
      · exact Or.inr ⟨hz, ⟨y, hy⟩, r, e1, fun d =>
          (Relation.TransGen.single (complex_graph_edges.edge he)).tail (complex_graph_edges.good_tuple_drop e2 d hz)⟩
    · by_cases hz : valuation_in_pred C t z
      · exact Or.inl ⟨hz, r.tail ⟨monomial_weight, e2, (p e1).tail (complex_graph_edges.edge he)⟩⟩
      · exact Or.inr ⟨hz, v, r, monomial_weight, fun d => ((p e1).tail (complex_graph_edges.edge he)).tail (complex_graph_edges.good_tuple_drop e2 d hz)⟩

variable {C t}
def param_matrix (hc : ∀ x, valuation_dichotomy_main.set_derivative_valuation_condition (C.S x) ∅) (hcov : ∀ w ∈ height_bound_system K t, ∃ x, (C.S x).base_valuation.IsEquiv w)
    (x0 : {x // valuation_in_pred C t x}) : Frame D t where
  V := {x // valuation_in_pred C t x}
  finite := by haveI := C.finite; infer_instance
  root := x0
  S x := C.S x.1
  iterated_derivation_evaluation x := x.2
  surjective_cover w hw := by
    obtain ⟨x, hx⟩ := hcov w hw
    exact ⟨⟨x, equiv_preserves_membership_complex_graph_reachability hw hx⟩, hx⟩
  set_deriv_val_cond x := hc x.1
  Adj := adjacent_pair_relation C t
  conn x := by
    rcases reachability_decomposition C t x0 x.1 (edge_reachability_total C _ _) with ⟨h, r⟩ | ⟨h, -⟩
    · exact r
    · exact absurd x.2 h

section iterated_derivation_evaluation
variable [IsUltrametricDist K] [IsAlgClosed K]

theorem normed_field_to_absolute_value_eq_norm (x : K) : NormedField.toAbsoluteValue K x = ‖x‖ := rfl

theorem gauss_norm_linear_polynomial (r : K) :
    (Polynomial.X - Polynomial.C r).gaussNorm (NormedField.toAbsoluteValue K) 1 = max 1 ‖r‖ := by
  have c0 : (Polynomial.X - Polynomial.C r).coeff 0 = -r := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  have c1 : (Polynomial.X - Polynomial.C r).coeff 1 = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero]
  have c2 : ∀ i, (Polynomial.X - Polynomial.C r).coeff (i + 2) = 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega), sub_zero]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · unfold Polynomial.gaussNorm
    split_ifs with h
    · refine Finset.sup'_le _ _ fun i _ => ?_
      match i with
      | 0 => rw [c0, normed_field_to_absolute_value_eq_norm, norm_neg, pow_zero, mul_one]; exact le_max_right _ _
      | 1 => rw [c1, normed_field_to_absolute_value_eq_norm, norm_one, one_pow, mul_one]; exact le_max_left _ _
      | i + 2 => rw [c2 i, normed_field_to_absolute_value_eq_norm, norm_zero, zero_mul]; exact le_trans zero_le_one (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_left _ _)
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 1)
    rwa [c1, normed_field_to_absolute_value_eq_norm, norm_one, one_pow, mul_one] at this
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 0)
    rwa [c0, normed_field_to_absolute_value_eq_norm, norm_neg, pow_zero, mul_one] at this

theorem approximation_by_integer_element_value_group_gamma_structure (w : Valuation F Γ) (hN : valuation_respects_norm K w) {t : F} (h1 : w t = 1) (hs : ∀ c : K, ¬ w (t - ι c) < 1)
    (r : K) : ∃ m : K, ‖m‖ = max 1 ‖r‖ ∧ w (t - ι r) = w (ι m) := by
  by_cases hr : ‖r‖ ≤ 1
  · refine ⟨1, by simp [max_eq_left hr], ?_⟩
    rw [map_one, map_one]
    refine le_antisymm ((w.map_sub _ _).trans (max_le h1.le ?_)) (not_lt.1 (hs r))
    simpa using (hN r 1).2 (by simpa using hr)
  · push_neg at hr
    refine ⟨r, (max_eq_right hr.le).symm, w.map_sub_eq_of_lt_right ?_⟩
    rw [h1]
    have : ¬ w (ι r) ≤ w (ι 1) := fun h => (not_le.2 hr) (by simpa using (hN r 1).1 h)
    simpa using lt_of_not_ge this

theorem polynomial_aeval_valuation_approximation (w : Valuation F Γ) (hN : valuation_respects_norm K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) (P : Polynomial K) :
    ∃ m : K, ‖m‖ = P.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧ w (Polynomial.aeval t P) = w (ι m) := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hm : ∀ P Q : Polynomial K, (P * Q).gaussNorm (NormedField.toAbsoluteValue K) 1 =
      P.gaussNorm (NormedField.toAbsoluteValue K) 1 * Q.gaussNorm (NormedField.toAbsoluteValue K) 1 :=
    fun P Q => Polynomial.gaussNorm_mul (c := 1) (hna := hna) (hc := one_pos) (p := P) (q := Q)
  have H_product_rule : ∀ s : Multiset K, ∃ m : K,
      ‖m‖ = (s.map fun a => Polynomial.X - Polynomial.C a).prod.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧
      w (Polynomial.aeval t (s.map fun a => Polynomial.X - Polynomial.C a).prod) = w (ι m) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      rw [Multiset.map_zero, Multiset.prod_zero, ← map_one Polynomial.C, Polynomial.gaussNorm_C, normed_field_to_absolute_value_eq_norm]
    | cons r s ih =>
      obtain ⟨m, hm1, exponential_inverse_for_level_two⟩ := ih
      obtain ⟨m', h_mul_le_mul_4, h_mul_le_mul_11⟩ := approximation_by_integer_element_value_group_gamma_structure w hN h1 hs r
      refine ⟨m' * m, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hm, gauss_norm_linear_polynomial, norm_mul, h_mul_le_mul_4, hm1]
      · simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rw [exponential_inverse_for_level_two, h_mul_le_mul_11]
  obtain ⟨m, h_coeff_eq_9, h2'⟩ := H_product_rule P.roots
  have e := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  refine ⟨P.leadingCoeff * m, ?_, ?_⟩
  · conv_rhs => rw [← e]
    rw [hm, Polynomial.gaussNorm_C, normed_field_to_absolute_value_eq_norm, norm_mul, h_coeff_eq_9]
  · conv_lhs => rw [← e]
    simp only [map_mul, Polynomial.aeval_C]
    rw [h2']

theorem valuation_in_special_set (w : Valuation F Γ) (hN : valuation_respects_norm K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) : w ∈ height_bound_system K t := by
  refine ⟨hN, fun P => ?_⟩
  obtain ⟨m, hm, e⟩ := polynomial_aeval_valuation_approximation w hN h1 hs P
  rw [e]
  refine le_antisymm ?_ (Finset.sup_le fun n _ => (hN _ _).2 ?_)
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P)
    rw [normed_field_to_absolute_value_eq_norm, one_pow, mul_one] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, norm_zero] at hi
      rw [hi, norm_eq_zero] at hm
      simp [hm]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun n => w (ι (P.coeff n)))
        (Polynomial.mem_support_iff.2 h0))
      exact le_antisymm ((hN _ _).2 (by rw [hm, hi])) ((hN _ _).2 (by rw [hm, hi]))
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P) (hc := zero_le_one) (i := n)
    rw [normed_field_to_absolute_value_eq_norm, one_pow, mul_one] at this
    rw [hm]; exact this
end iterated_derivation_evaluation

theorem valuation_bound_trivial {S : complex_structure_derivation_valuation_complex 2 K F D} (d : S.Dir) {g : F} (h : S.base_valuation g ≤ 1) (ho : valuation_int_part (S.w d g) = 0) :
    S.w d g ≤ 1 := by
  by_cases permuted_u_nonzero : g = 0
  · simp [permuted_u_nonzero]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 permuted_u_nonzero
  have hx0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 permuted_u_nonzero
  rw [lex_order_le_iff_lex_order_valuation_injectivity hx0 one_ne_zero] at h
  rw [lex_order_le_iff_lex_order_valuation_injectivity hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.valuation_int_zero g] at h'⟩

theorem weighted_by_measure (S : complex_structure_derivation_valuation_complex 2 K F D) {t : F} (homogeneous_submodule_as_span : ¬ (S.base_valuation t = 1 ∧ ∀ c : K, ¬ S.base_valuation (t - ι c) < 1)) :
    (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.base_valuation t) 1 with h | h | h
  · exact Or.inl fun d => (lt_one_implies_w_lt_one (S := S) d h).le
  · push_neg at homogeneous_submodule_as_span
    obtain ⟨c, hc⟩ := homogeneous_submodule_as_span h
    left; intro d
    have hc1 : S.base_valuation (ι c) ≤ 1 := by
      have := S.base_valuation.map_sub t (t - ι c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - ι c) (ι c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (lt_one_implies_w_lt_one (S := S) d hc).le (valuation_bound_trivial d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using strict_implies_w_strict (S := S) d (show S.base_valuation 1 < S.base_valuation t by simpa using h)

theorem exists_unit_valuation_complex_graph_reachability (C : Complex 2 K F D base closure_set) (core : Core C) {t : F} (h1 : (1 : F) ∈ base) (product_valuation_bound_relation_valuation_construction : t ∈ base)
    (hT : ∀ δ, t ∈ closure_set δ) (hD : D t ≠ 0) :
    ∃ x, (C.S x).base_valuation t = 1 ∧ ∀ c : K, ¬ (C.S x).base_valuation (t - ι c) < 1 := by
  by_contra hno
  push_neg at hno
  have sg : ∀ x, (∀ d, (C.S x).w d t ≤ 1) ∨ ∀ d, 1 < (C.S x).w d t := fun x =>
    weighted_by_measure (C.S x) fun ⟨a, b⟩ => by obtain ⟨c, hc⟩ := hno x a; exact b c hc
  have t0 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  obtain ⟨x, d, hx⟩ := core.full t product_valuation_bound_relation_valuation_construction 1 h1 (by rwa [div_one])
  obtain ⟨x', d', hx'⟩ := core.full 1 h1 t product_valuation_bound_relation_valuation_construction (by
    intro h
    have := D.leibniz t (1 / t)
    rw [mul_one_div_cancel t0, D.map_one_eq_zero, h, smul_zero, zero_add, smul_eq_mul] at this
    exact hD (by simpa [t0] using this.symm))
  rw [map_one] at hx hx'
  have key : ∀ z, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x z →
      ∀ d, (C.S z).w d t ≤ 1 := by
    intro z hz
    induction hz with
    | refl => exact (sg x).resolve_right fun h => lt_asymm hx (h d)
    | @tail y z _ hyz ih =>
      obtain ⟨e1, e2, he⟩ := hyz
      obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
      have := (hl t (hT _)).2.2
      exact (sg z).resolve_right fun h => not_le.2 (h e2) (this.1 (ih e1))
  exact not_lt.2 (key x' (edge_reachability_total C _ _) d') hx'

theorem exists_satisfying_predicate [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base closure_set) (core : Core C)
    (hN : ∀ x, valuation_respects_norm K (C.S x).base_valuation) {t : F} (h1 : (1 : F) ∈ base) (product_valuation_bound_relation_valuation_construction : t ∈ base) (hT : ∀ δ, t ∈ closure_set δ)
    (hD : D t ≠ 0) : ∃ x, valuation_in_pred C t x := by
  obtain ⟨x, a, b⟩ := exists_unit_valuation_complex_graph_reachability C core h1 product_valuation_bound_relation_valuation_construction hT hD
  exact ⟨x, valuation_in_special_set _ (hN x) a b⟩

end bounded_height_framework.valuation_derivation_core.galois_orbit_finiteness_3
