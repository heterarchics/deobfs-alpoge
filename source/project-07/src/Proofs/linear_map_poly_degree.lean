import Proofs.polar_sector_bijections

noncomputable section
namespace bounded_height_framework.valid_construction.sector_bijection_conjectures
open MvPolynomial bounded_height_framework.valid_construction.hilbert_irreducibility_main bounded_height_framework.valid_construction.diophantine_approximation_and_lattice_counting

namespace linear_map_algebra

def linear_2 {K : Type*} [CommRing K] (a b c d : K) : Fin 2 → MvPolynomial (Fin 2) K :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1]

@[simp] theorem eval_linear_map_zero {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (linear_2 a b c d 0) = a * x 0 + b * x 1 := by
  simp [linear_2]

@[simp] theorem eval_linear_map_one {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (linear_2 a b c d 1) = c * x 0 + d * x 1 := by
  simp [linear_2]

theorem eval_aeval_commutes_linear_map_algebra {K : Type*} [CommRing K] (x : Fin 2 → K) (T : Fin 2 → MvPolynomial (Fin 2) K)
    (p : MvPolynomial (Fin 2) K) : eval x (aeval T p) = eval (fun i => eval x (T i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add (aeval T), map_add (eval x), hp, hq, map_add]
  | mul_X p i hp => rw [map_mul (aeval T), map_mul (eval x), hp, aeval_X, map_mul, eval_X]

theorem inverse_linear_maps_compose_to_id {K : Type*} [CommRing K] [IsDomain K] [Infinite K] (a b c d a' b' c' d' : K)
    (h : ∀ x y : K, a * (a' * x + b' * y) + b * (c' * x + d' * y) = x ∧
      c * (a' * x + b' * y) + d * (c' * x + d' * y) = y) :
    (aeval (linear_2 a' b' c' d')).comp (aeval (linear_2 a b c d)) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    refine MvPolynomial.funext fun x => ?_ <;>
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, eval_aeval_commutes_linear_map_algebra, eval_linear_map_zero,
      eval_linear_map_one, eval_X]
  · exact (h (x 0) (x 1)).1
  · exact (h (x 0) (x 1)).2

theorem const_times_var_total_degree {K : Type*} [CommRing K] [Nontrivial K] (a : K) (j : Fin 2) :
    (C a * X j : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

theorem linear_map_poly_total_degree {K : Type*} [CommRing K] [Nontrivial K] (a b c d : K) (i : Fin 2) :
    (linear_2 a b c d i).totalDegree ≤ 1 := by
  fin_cases i <;>
    exact (totalDegree_add _ _).trans (max_le (const_times_var_total_degree _ _) (const_times_var_total_degree _ _))

theorem aeval_degree_bound_linear_map_algebra {K : Type*} [CommRing K] [Nontrivial K]
    (T : Fin 2 → MvPolynomial (Fin 2) K) (hT : ∀ i, (T i).totalDegree ≤ 1)
    (f : MvPolynomial (Fin 2) K) : (aeval T f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hT i))

theorem determinant_squared_eq_one (p : linear_sector_transform) : (p.a * p.d - p.b * p.c) * (p.a * p.d - p.b * p.c) = 1 := by
  rcases p.det with h | h <;> rw [h] <;> norm_num

theorem det_eq_one_linear_map_algebra {R : Type*} [CommRing R] (p : linear_sector_transform) :
    ((p.a : R) * p.d - p.b * p.c) * ((p.a : R) * p.d - p.b * p.c) = 1 := by
  have h := congrArg (Int.cast : ℤ → R) (determinant_squared_eq_one p)
  push_cast at h
  exact h

def scaled_inverse_apply (p : linear_sector_transform) (w : ℤ × ℤ) : ℤ × ℤ :=
  ((p.a * p.d - p.b * p.c) * (p.d * w.1 - p.b * w.2), (p.a * p.d - p.b * p.c) * (p.a * w.2 - p.c * w.1))

theorem scaled_inverse_is_inverse (p : linear_sector_transform) (w : ℤ × ℤ) :
    p.a * (scaled_inverse_apply p w).1 + p.b * (scaled_inverse_apply p w).2 = w.1 ∧ p.c * (scaled_inverse_apply p w).1 + p.d * (scaled_inverse_apply p w).2 = w.2 :=
  ⟨by simp only [scaled_inverse_apply]; linear_combination w.1 * determinant_squared_eq_one p,
    by simp only [scaled_inverse_apply]; linear_combination w.2 * determinant_squared_eq_one p⟩

theorem scaled_inverse_injective (p : linear_sector_transform) : Function.Injective (scaled_inverse_apply p) := fun w w' h => by
  have h1 := scaled_inverse_is_inverse p w
  have h2 := scaled_inverse_is_inverse p w'
  rw [h] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

theorem scaled_inverse_preserves_set {p : linear_sector_transform} {w : ℤ × ℤ} (hw : ((w.1 : ℚ), (w.2 : ℚ)) ∈ rational_line_region p.α) :
    (((scaled_inverse_apply p w).1 : ℚ), ((scaled_inverse_apply p w).2 : ℚ)) ∈ p.set := by
  have h := scaled_inverse_is_inverse p w
  have e1 : (p.a : ℚ) * ((scaled_inverse_apply p w).1 : ℚ) + p.b * ((scaled_inverse_apply p w).2 : ℚ) = w.1 := by exact_mod_cast h.1
  have e2 : (p.c : ℚ) * ((scaled_inverse_apply p w).1 : ℚ) + p.d * ((scaled_inverse_apply p w).2 : ℚ) = w.2 := by exact_mod_cast h.2
  show ((p.a : ℚ) * _ + p.b * _, (p.c : ℚ) * _ + p.d * _) ∈ rational_line_region p.α
  rw [e1, e2]
  exact hw

def matrix_to_alg_hom_pair (p : linear_sector_transform) : Fin 2 → lie_adjoint_and_bilinear_forms := linear_2 (p.a : ℚ) p.b p.c p.d

def inverse_matrix_to_alg_hom_pair (p : linear_sector_transform) : Fin 2 → lie_adjoint_and_bilinear_forms :=
  linear_2 (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b))
    (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a)

theorem inverse_composed_with_forward_is_id (p : linear_sector_transform) : (aeval (inverse_matrix_to_alg_hom_pair p)).comp (aeval (matrix_to_alg_hom_pair p)) = AlgHom.id ℚ lie_adjoint_and_bilinear_forms :=
  inverse_linear_maps_compose_to_id _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * det_eq_one_linear_map_algebra (R := ℚ) p,
      by linear_combination y * det_eq_one_linear_map_algebra (R := ℚ) p⟩

theorem forward_composed_with_inverse_is_id (p : linear_sector_transform) : (aeval (matrix_to_alg_hom_pair p)).comp (aeval (inverse_matrix_to_alg_hom_pair p)) = AlgHom.id ℚ lie_adjoint_and_bilinear_forms :=
  inverse_linear_maps_compose_to_id _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * det_eq_one_linear_map_algebra (R := ℚ) p,
      by linear_combination y * det_eq_one_linear_map_algebra (R := ℚ) p⟩

def subst (p : linear_sector_transform) : lie_adjoint_and_bilinear_forms ≃ₐ[ℚ] lie_adjoint_and_bilinear_forms :=
  AlgEquiv.ofAlgHom (aeval (inverse_matrix_to_alg_hom_pair p)) (aeval (matrix_to_alg_hom_pair p)) (inverse_composed_with_forward_is_id p) (forward_composed_with_inverse_is_id p)

theorem subst_eval_formula (p : linear_sector_transform) (z : ℚ × ℚ) : half_module (subst p) z =
    ((((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) * z.1 + (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b)) * z.2,
      (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) * z.1 + (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a) * z.2) := by
  simp only [half_module, subst, AlgEquiv.ofAlgHom_apply, aeval_X, ev, inverse_matrix_to_alg_hom_pair, eval_linear_map_zero, eval_linear_map_one]
  simp

theorem subst_agrees_with_scaled_inverse (p : linear_sector_transform) (w : ℤ × ℤ) :
    half_module (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = (((scaled_inverse_apply p w).1 : ℚ), ((scaled_inverse_apply p w).2 : ℚ)) := by
  rw [subst_eval_formula]
  refine Prod.ext ?_ ?_ <;> simp only [scaled_inverse_apply] <;> push_cast <;> ring

theorem subst_preserves_total_degree_linear_map_algebra (p : linear_sector_transform) (f : lie_adjoint_and_bilinear_forms) : (subst p f).totalDegree = f.totalDegree := by
  refine le_antisymm (aeval_degree_bound_linear_map_algebra _ (linear_map_poly_total_degree _ _ _ _) f) ?_
  have h : aeval (matrix_to_alg_hom_pair p) (subst p f) = f := AlgHom.congr_fun (forward_composed_with_inverse_is_id p) f
  calc f.totalDegree = (aeval (matrix_to_alg_hom_pair p) (subst p f)).totalDegree := by rw [h]
    _ ≤ (subst p f).totalDegree := aeval_degree_bound_linear_map_algebra _ (linear_map_poly_total_degree                     _ _ _ _) _

theorem subst_maps_zero_to_zero (p : linear_sector_transform) : half_module (subst p) 0 = 0 := by
  rw [subst_eval_formula]
  simp

theorem subst_is_surjective_on_integer_pairs (p : linear_sector_transform) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, half_module (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2), ?_⟩
  rw [subst_eval_formula]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination (z.1 : ℚ) * det_eq_one_linear_map_algebra (R := ℚ) p
  · linear_combination (z.2 : ℚ) * det_eq_one_linear_map_algebra (R := ℚ) p

theorem set_covered_by_substitution_image (p : linear_sector_transform) : p.set ⊆ half_module (subst p) '' rational_line_region p.α := by
  intro z hz
  refine ⟨((p.a : ℚ) * z.1 + p.b * z.2, (p.c : ℚ) * z.1 + p.d * z.2), hz, ?_⟩
  rw [subst_eval_formula]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination z.1 * det_eq_one_linear_map_algebra (R := ℚ) p
  · linear_combination z.2 * det_eq_one_linear_map_algebra (R := ℚ) p

theorem set_monotone_in_alpha {q α : ℝ} (hq : 0 < q) (eval_eq_deriv : q ≤ α) : rational_line_region q ⊆ rational_line_region α := by
  rintro z ⟨h0, h1⟩
  have k_nonneg : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right eval_eq_deriv hx)⟩

theorem nonneg_poly_positive_on_set (hR : degree_ge3_implies_one_of_two_properties) (hC : non_injectivity_on_fewpoints_set) {g : lie_adjoint_and_bilinear_forms} {α : ℝ}
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_line_region α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_line_region α → 0 ≤ val g z) (hnt : ¬ degenerate_or_pell_form g)
    (hd : 3 ≤ g.totalDegree) {q : ℚ} (hq : 0 < q) (eval_eq_deriv : (q : ℝ) ≤ α) : bounded_value_set_cardinality g (rational_line_region q) := by
  have hsub := set_monotone_in_alpha (by exact_mod_cast hq) eval_eq_deriv
  rcases hR g q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC g _ h (hinj.mono fun z hz => hsub hz)).elim
  · exact absurd h hnt
  · exact absurd ⟨1, 0, one_pos, fun z hz _ _ => hnn z (hsub hz)⟩ hb

theorem nonneg_poly_positive_on_alpha (hL : filter_properties_axiom) (hR : degree_ge3_implies_one_of_two_properties) (hY : dense_subspace_structure) (hC : non_injectivity_on_fewpoints_set)
    {g : lie_adjoint_and_bilinear_forms} {α : ℝ} (hα : 0 < α)
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_line_region α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_line_region α → 0 ≤ val g z) (hnt : ¬ degenerate_or_pell_form g)
    (hd : 3 ≤ g.totalDegree) : bounded_value_set_cardinality g (rational_line_region α) := by
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ := (hY g α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right hnt
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans integral_valued_implies_bounded_denominator
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right integral_valued_implies_bounded_denominator hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL g).1 _ _ ?_ ((hL g).2.1 _ _
      (nonneg_poly_positive_on_set hR hC hinj hnn hnt hd (by exact_mod_cast hq) norm_inv_two_rat_le_one.le)
      ((hL g).2.1 _ _ hs ((hL g).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have k_nonneg : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
    by_cases hz : (z.2 : ℝ) ≤ c
    · refine Or.inr (Or.inr ?_)
      show |z.2| ≤ A
      rw [abs_of_nonneg h0]
      exact_mod_cast hz.trans hA.le
    by_cases hz' : (z.2 : ℝ) ≤ q * z.1
    · exact Or.inl ⟨h0, hz'⟩
    rw [not_le] at hz hz'
    refine Or.inr (Or.inl ⟨?_, hz⟩)
    simp only [Rat.cast_one, Real.rpow_one]
    have e1 : α⁻¹ * z.2 ≤ z.1 := by rwa [inv_mul_le_iff₀ hα]
    have e2 : (q : ℝ) * (z.1 - (α⁻¹ + κ) * z.2) < 0 := by nlinarith
    have eval_rename_sum_inr_eq_aeval_map : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact nonneg_poly_positive_on_set hR hC hinj hnn hnt hd (by exact_mod_cast hα) le_rfl

theorem nonneg_poly_positive_on_subgrid (hL : filter_properties_axiom) (h_symplectic_invariance : algebraic_equivariance_properties) (hR : degree_ge3_implies_one_of_two_properties) (hY : dense_subspace_structure)
    (hC : non_injectivity_on_fewpoints_set) {f : lie_adjoint_and_bilinear_forms} {S : Set (ℚ × ℚ)} (hnt : ¬ degenerate_or_pell_form f)
    (hinj : Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z) (hd : 3 ≤ f.totalDegree)
    (p : linear_sector_transform) (hp : p.set ⊆ S) : bounded_value_set_cardinality f p.set := by
  obtain ⟨homogeneous_form_eval_diophantine_approximation_main_2, -, -, volume_real_thin_eq, -, -, homogeneous_submodule_as_span⟩ := h_symplectic_invariance (subst p) f (rational_line_region p.α) (subst_maps_zero_to_zero p)
  have complex_sign_to_zmod2 : ∀ w : ℤ × ℤ, val (subst p f) w = val f (scaled_inverse_apply p w) := fun w => by
    show ev (subst p f) _ = ev f _
    rw [homogeneous_form_eval_diophantine_approximation_main_2, subst_agrees_with_scaled_inverse]
  refine (hL f).1 _ _ (set_covered_by_substitution_image p) (homogeneous_submodule_as_span (subst_is_surjective_on_integer_pairs p)
    (nonneg_poly_positive_on_alpha hL hR hY hC p.pos ?_ ?_ (fun h => hnt (volume_real_thin_eq h)) (by rw [subst_preserves_total_degree_linear_map_algebra]; exact hd)))
  · intro w hw w' hw' h
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2] at h
    exact scaled_inverse_injective p (hinj (hp (scaled_inverse_preserves_set hw)) (hp (scaled_inverse_preserves_set hw')) h)
  · intro w hw
    rw [complex_sign_to_zmod2]
    exact hnn _ (hp (scaled_inverse_preserves_set hw))

end linear_map_algebra

open linear_map_algebra in
theorem main_conjecture_chain_holds : main_conjecture_chain_sector_bijection_conjectures := by
  intro hL h_symplectic_invariance hR hY hC hT hF f S hS hP hd
  obtain ⟨P, -, h_weighted_homog_sum⟩ := hS
  have hnt : ¬ degenerate_or_pell_form f := fun ht => by
    obtain ⟨n, hn⟩ := hF f (hT f ht)
    obtain ⟨z, -, hz⟩ := hP.surjOn ⟨n, rfl⟩
    exact hn ⟨z, hz⟩
  have hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z := fun z hz => by
    obtain ⟨n, hn⟩ := hP.mapsTo hz
    rw [← hn]
    exact Nat.cast_nonneg n
  have hU : ∀ Q : List linear_sector_transform, (∀ p ∈ Q, p.set ⊆ S) → bounded_value_set_cardinality f {z | ∃ p ∈ Q, z ∈ p.set} := by
    intro Q
    induction Q with
    | nil => exact fun _ => (hL f).1 _ _ (fun z hz => by simp at hz) ((hL f).2.2 0).1
    | cons p Q ih =>
      intro hQ
      refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (nonneg_poly_positive_on_subgrid hL h_symplectic_invariance hR hY hC hnt hP.injOn hnn hd p
        (hQ p List.mem_cons_self)) (ih fun q hq => hQ q (List.mem_cons_of_mem _ hq)))
      rintro z ⟨q, hq, hz⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl hz
      · exact Or.inr ⟨q, hq, hz⟩
  exact (hL f).1 _ _ (fun z hz => (h_weighted_homog_sum z).1 hz) (hU P fun p hp z hz => (h_weighted_homog_sum z).2 ⟨p, hp, hz⟩)

end bounded_height_framework.valid_construction.sector_bijection_conjectures
