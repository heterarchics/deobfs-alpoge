import Proofs.factorial_unit_jacobson
import Proofs.bilinear_cocycle_identities

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open algebraic_group_decomposition (G approx_condition_A unit_separated_ring)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : sq_matrix n A}

theorem multidim_character_sum (γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H A) {S} {y : vec_2 n A} (h : ∀ a, -H.wt a ∉ S → (transpose_relation H.L A *ᵥ y) a = 0) : y ∈ algebraic_group_decomposition.vanishing_submodule_algebraic_group_decomposition H A S := by
  obtain ⟨v, a, b, -⟩ := algebraic_group_decomposition.nearest_vanishing_decomp (H := H) S y
  have : transpose_relation H.L A *ᵥ (v - y) = 0 := funext fun i => by
    by_cases e : -H.wt i ∈ S
    · exact algebraic_group_decomposition.a1_2 b (not_not.2 e)
    · rw [mulVec_sub, Pi.sub_apply, algebraic_group_decomposition.a1_2 a e, h i e, sub_zero]; rfl
  have : v - y = 0 := by rw [← one_mulVec (v - y), ← nonsing_inv_mul _ γ.transpose_relation, ← mulVec_mulVec, this, mulVec_zero]
  exact sub_eq_zero.1 this ▸ a
theorem double_ad_action_sum (u : IsUnit (transpose_relation H.L A).det) : ∑ i, ad H.L A ((transpose_relation H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = 1 := by
  have d : ∀ i x, ((transpose_relation H.L A)⁻¹ *ᵥ Pi.single i 1) ⬝ᵥ transpose_relation H.L A *ᵥ x = x i := fun i x => by
    rw [L.dot_product_symmetry, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, dotProduct_single, mul_one]
  have : transpose_relation H.L A * ∑ i, ad H.L A ((transpose_relation H.L A)⁻¹ *ᵥ Pi.single i 1) * ad H.L A (Pi.single i 1) = transpose_relation H.L A := L.matrix_bilinear_form_injective fun x y => by
    rw [L.ad_trace_bilinear_form, ← mulVec_mulVec, sum_mulVec, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mulVec_mulVec, ← neg_neg (x ⬝ᵥ _), ← L.ad_skew_orthogonality, L.ad_antisymmetric_simultaneous_diagonalization_lie _ x, L.ad_antisymmetric_simultaneous_diagonalization_lie _ y, mulVec_neg, neg_dotProduct, dotProduct_neg,
      neg_neg, L.ad_skew_orthogonality, neg_neg, d, mulVec_mulVec, mulVec_single_one]; rfl
  rw [← nonsing_inv_mul_cancel_left _ (∑ i, _) u, this, nonsing_inv_mul _ u]
theorem double_bracket_vanishes (γ : algebraic_group_decomposition.hypothesis_structure_nonzero_weights H A) (q : A →+* B) (s : Function.Surjective q) (sq : ∀ x ∈ RingHom.ker q, ∀ y ∈ RingHom.ker q, x * y = 0)
    {h : sq_matrix n B} (a : weight_condition_and_lattice_diff H Λ h) : ∃ g, weight_condition_and_lattice_diff H Λ g ∧ g.map q = h := by
  classical
  have un : ∀ g : sq_matrix n A, g.map q = h → IsUnit g.det := fun g e => by
    obtain ⟨y, hy⟩ := (bounded_det_F a).exists_right_inv
    obtain ⟨y, rfl⟩ := s y
    have : g.det * y - 1 ∈ RingHom.ker q := by
      rw [RingHom.mem_ker, map_sub, map_mul, q.map_det, RingHom.mapMatrix_apply, e, hy, map_one, sub_self]
    exact .of_mul_eq_one (y * (2 - g.det * y)) (by linear_combination -sq _ this _ this)
  choose t ht using s
  let g : sq_matrix n A := of fun i j => if H.wt i - H.wt j ∈ Λ then t (h i j) else 0
  have e : g.map q = h := Matrix.ext fun i j => by
    by_cases z : H.wt i - H.wt j ∈ Λ
    · exact (congrArg q (if_pos z)).trans (ht _)
    · exact (congrArg q (if_neg z)).trans ((map_zero q).trans (centralizer_iff_commutes_with_diagonals.2 a.2 i j z).symm)
  have sg : g ∈ approx_condition_A H A Λ := fun i j z => if_neg z
  have hI : ∀ x, (ad H.L A (g *ᵥ x) * g - g * ad H.L A x).map q = 0 := fun x => by
    rw [Matrix.map_sub _ (map_sub q), Matrix.map_mul, Matrix.map_mul, ← map_ad_map, ← map_ad_map, ← phi_mul_vec_compat, e, a.1.2, sub_self]
  have N := hensel_unique_root (L.ad_linear_map_simultaneous_diagonalization_lie H.L A) L.ad_antisymmetric_simultaneous_diagonalization_lie L.twisted_discriminant (double_ad_action_sum γ.transpose_relation) (fun y => by
      rw [← L.ad_eq_linear_map, ← mul_nonsing_inv_cancel_right _ (ad H.L A y)ᵀ γ.transpose_relation, L.ad_transpose_anti_commute, neg_mul, mul_neg, mul_assoc,
        nonsing_inv_mul_cancel_left _ _ γ.transpose_relation])
    sq (mul_nonsing_inv _ (un g e)) (fun x i j => congrFun₂ (hI x) i j) rfl
  simp only [← L.ad_eq_linear_map] at N
  refine (fun {f : sq_matrix n A} (N : L.parabolic_automorphism_structure H.L f) (s : f ∈ approx_condition_A H A Λ) (e' : f.map q = h) =>
    (⟨f, ⟨⟨(isUnit_iff_isUnit_det _).2 (un _ e'), N⟩, centralizer_iff_commutes_with_diagonals.1 s⟩, e'⟩ : ∃ g, weight_condition_and_lattice_diff H Λ g ∧ g.map q = h)) N
      (sub_mem sg (sum_mem fun i _ => ?_)) ?_
  · have s1 := algebraic_group_decomposition.single_in_vanishing (H := H) (R := A) (S := {H.wt i}) rfl
    refine algebraic_group_decomposition.weight_support_mul (S := {v | v + H.wt i ∈ Λ}) (S' := {v | v - H.wt i ∈ Λ})
      (algebraic_group_decomposition.ad_vanishing_in_weight_support (algebraic_group_decomposition.mulVec_composite_vanishing sg (multidim_character_sum γ (S := {-H.wt i}) fun b z => ?_) ?_)) (sub_mem (algebraic_group_decomposition.weight_support_mul (S := {v | v - H.wt i ∈ Λ})
        (algebraic_group_decomposition.ad_vanishing_in_weight_support (algebraic_group_decomposition.mulVec_composite_vanishing sg s1 ?_)) sg fun v x w y => ?_) (algebraic_group_decomposition.weight_support_mul sg (algebraic_group_decomposition.ad_vanishing_in_weight_support s1) ?_)) fun v x w y => ?_
    · rw [mulVec_mulVec, mul_nonsing_inv _ γ.transpose_relation, one_mulVec]; exact Pi.single_eq_of_ne (fun f => z (by rw [f]; rfl)) _
    · rintro v x _ rfl; simpa using x
    · rintro v x _ rfl; simpa using x
    · have := Λ.add_mem x y; rwa [sub_add_eq_add_sub] at this
    · rintro v x _ rfl; simpa using x
    · exact Set.mem_of_eq_of_mem (show v + w = v + H.wt i + (w - H.wt i) by abel) (Λ.add_mem x y)
  · rw [Matrix.map_sub _ (map_sub q), e, sub_eq_self, ← RingHom.mapMatrix_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [RingHom.mapMatrix_apply, Matrix.map_mul, hI, mul_zero]

theorem equiv_iff_matrix_eq : has_relatively_compact_range p k g g' ↔ g.map (mk (span {(p : A) ^ k})) = g'.map (mk (span {(p : A) ^ k})) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem adjugate_identity_with_exponential : has_relatively_compact_range p k g g' ↔ ∃ X, g = g' + (p : A) ^ k • X := ⟨fun h => by
    choose X hX using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of X, eq_add_of_sub_eq' (Matrix.ext hX)⟩,
  fun ⟨X, e⟩ i j => Ideal.mem_span_singleton.2 ⟨X i j, congrFun₂ (sub_eq_of_eq_add' e) i j⟩⟩
theorem congruence_mod_p_k_reflexive : has_relatively_compact_range p k g g := equiv_iff_matrix_eq.2 rfl
theorem equiv_symm_divisibility_relation_filtration (h : has_relatively_compact_range p k g g') : has_relatively_compact_range p k g' g := equiv_iff_matrix_eq.2 (equiv_iff_matrix_eq.1 h).symm
theorem equiv_trans_divisibility_relation_filtration (h : has_relatively_compact_range p k g g') (h' : has_relatively_compact_range p k g' g'') : has_relatively_compact_range p k g g'' := equiv_iff_matrix_eq.2 ((equiv_iff_matrix_eq.1 h).trans (equiv_iff_matrix_eq.1 h'))
theorem block_diagonal_map_mul {f f' : sq_matrix n A} (h : has_relatively_compact_range p k g g') (h' : has_relatively_compact_range p k f f') : has_relatively_compact_range p k (g * f) (g' * f') :=
  equiv_iff_matrix_eq.2 (by rw [Matrix.map_mul, Matrix.map_mul, equiv_iff_matrix_eq.1 h, equiv_iff_matrix_eq.1 h'])
theorem congruence_mod_p_k_weakening {j : ℕ} (e : j ≤ k) (h : has_relatively_compact_range p k g g') : has_relatively_compact_range p j g g' := fun a b =>
  Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e) (h a b)
theorem prod_X_sub_C_map (h : has_relatively_compact_range p k g g') (f : A →+* B) : has_relatively_compact_range p k (g.map f) (g'.map f) := fun i j => Ideal.mem_span_singleton.2 (by
  simpa using map_dvd f (Ideal.mem_span_singleton.1 (h i j)))
theorem congruence_mod_p_zero_trivial : has_relatively_compact_range p 0 g g' := fun _ _ => Ideal.mem_span_singleton.2 (by simp)
theorem congruence_mod_p_k_cancellation {f : sq_matrix n A} (u : IsUnit f.det) (h : has_relatively_compact_range p k (g * f) (g' * f)) : has_relatively_compact_range p k g g' := by
  simpa only [mul_nonsing_inv_cancel_right _ _ u] using block_diagonal_map_mul h (congruence_mod_p_k_reflexive (g := f⁻¹))
theorem map_eq_of_congruent_mod_p_pow (h : has_relatively_compact_range p (k + 1) g g') {f : A →+* B} (e : (p : B) = 0) : g.map f = g'.map f := Matrix.ext fun i j =>
  sub_eq_zero.1 (by simpa [e] using prod_X_sub_C_map h f i j)
theorem has_transition (P : p_adic_complete_regular p A) {x : A} (h : ∀ j, mk (span {(p : A) ^ j}) x = 0) : x = 0 :=
  p_adic_quotient_completion.krull_intersection_zero P.2 fun j => Ideal.span_singleton_pow (p : A) j ▸ Ideal.Quotient.eq_zero_iff_mem.1 (h j)
theorem isUnit_of_isUnit_mod_p_pow (P : p_adic_complete_regular p A) {x : A} (h : IsUnit (mk (span {(p : A) ^ (k + 1)}) x)) : IsUnit x :=
  haveI := isLocalHom_of_le_jacobson_bot (span {(p : A) ^ (k + 1)})
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ (twisted_discriminant P) _ k.succ_pos))
  (isUnit_map_iff _ x).1 h
theorem extend_finset_ring_equiv (P : p_adic_complete_regular p A) (h : ∀ j, weight_condition_and_lattice_diff H Λ (g.map (mk (span {(p : A) ^ j})))) : weight_condition_and_lattice_diff H Λ g :=
  ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_isUnit_mod_p_pow (k := 0) P (by rw [RingHom.map_det]; exact bounded_det_F (h 1))), fun x => Matrix.ext fun a b =>
    sub_eq_zero.1 (has_transition P fun j => by
      have := (h j).1.2 (mk _ ∘ x)
      rw [phi_mul_vec_compat, map_ad_map, map_ad_map, ← Matrix.map_mul, ← Matrix.map_mul] at this
      exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun₂ this a b)))⟩,
   centralizer_iff_commutes_with_diagonals.1 fun a b z => has_transition P fun j => centralizer_iff_commutes_with_diagonals.2 (h j).2 a b z⟩
theorem lift_congruent_integral_element (γ : unit_separated_ring H A) (P : p_adic_complete_regular p A) (a : weight_condition_and_lattice_diff H Λ (g.map (mk (span {(p : A) ^ (k + 1)})))) :
    ∃ g', weight_condition_and_lattice_diff H Λ g' ∧ has_relatively_compact_range p (k + 1) g' g := by
  have le : ∀ {i j : ℕ}, i ≤ j → span {(p : A) ^ j} ≤ span {(p : A) ^ i} := fun e =>
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ e)
  let X := fun j => {f : sq_matrix n A // weight_condition_and_lattice_diff H Λ (f.map (mk (span {(p : A) ^ (k + 1 + j)})))}
  have st : ∀ j (f : X j), ∃ f' : X (j + 1), has_relatively_compact_range p (k + 1 + j) f'.1 f.1 := fun j f => by
    obtain ⟨y, hy, e⟩ := double_bracket_vanishes (γ.map (mk _)).tohypothesis_structure_nonzero_weights (Ideal.Quotient.factor (le (k + 1 + j).le_succ))
      (Ideal.Quotient.factor_surjective _) (fun x hx y hy => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine (map_mul _ x y).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (le (j := k + 1 + j + (k + 1 + j)) (by omega) ?_))
        rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]
        exact Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.1 hx) (Ideal.Quotient.eq_zero_iff_mem.1 hy)) f.2
    choose t ht using fun a b => Ideal.Quotient.mk_surjective (y a b)
    obtain rfl : (of t).map (mk _) = y := Matrix.ext ht
    exact ⟨⟨of t, hy⟩, equiv_iff_matrix_eq.2 e⟩
  choose F hF using st
  let s : ∀ j, X j := Nat.rec ⟨g, a⟩ F
  have hs : ∀ j, has_relatively_compact_range p (k + 1 + j) (s (j + 1)).1 (s j).1 := fun j => hF j _
  choose t ht using fun a b => p_adic_quotient_completion.telescoping_adic_limit P.2 (fun j => (s j).1 a b) fun j =>
    Ideal.span_singleton_pow (p : A) j ▸ congruence_mod_p_k_weakening (by omega) (equiv_symm_divisibility_relation_filtration (hs j)) a b
  have ht' : ∀ j, has_relatively_compact_range p j (of t) (s j).1 := fun j => equiv_symm_divisibility_relation_filtration fun a b => Ideal.span_singleton_pow (p : A) j ▸ ht a b j
  have h0 : ∀ j, has_relatively_compact_range p (k + 1) (s j).1 g := Nat.rec congruence_mod_p_k_reflexive fun j h => equiv_trans_divisibility_relation_filtration (congruence_mod_p_k_weakening (by omega) (hs j)) h
  exact ⟨of t, extend_finset_ring_equiv P fun j => equiv_iff_matrix_eq.1 (ht' j) ▸ map_weight_support_and_adic_conditions_3 (s j).2 (Ideal.Quotient.factor (le (by omega))), 
    equiv_trans_divisibility_relation_filtration (ht' (k + 1)) (h0 (k + 1))⟩

theorem congruence_lifting_main_result : congruence_lifting_property := fun _ _ _ σ => let ⟨c, c0, parameterized_level_map⟩ := σ.parameterized_level_map
  ⟨c, c0, fun _ _ _ hp hc _ A _ _ k P kappa_injective => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero kappa_injective.ne'
    exact lift_congruent_integral_element (parameterized_level_map c le_rfl A (factorial_unit_in_local_ring hp hc (twisted_discriminant P))).1 P⟩

end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
