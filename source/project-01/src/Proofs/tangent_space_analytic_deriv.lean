import Proofs.iterated_directional_derivative
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology derivation_frame_existence MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace ideal_saturation_main_theorems.tangent_space_analytic_derivative
variable {k A J J' : Type} [Field k] [CommRing A] {σ : monomial_kind} {p q N : ℕ}

theorem gen_specialization_iff (G : J → exponential_map_posdef N A) (φ : A →+* ℂ) (x : Fin N → ℂ) : is_pull_family (gen G) φ x ↔ x ∈ span_set (span_2 φ G) :=
  and_congr_right fun _ => ⟨fun h j => (eval_map φ x (G j)).trans (h _ (Ideal.subset_span ⟨j, rfl⟩)), fun h _ m =>
    (Ideal.span_le (I := RingHom.ker (eval₂Hom φ x))).2 (by
      rintro _ ⟨j, rfl⟩
      exact (eval_map φ x (G j)).symm.trans (h j)) m⟩

theorem tangent_space_iff_jacobian_kernel {G : J → exponential_map_posdef N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : is_pull_family (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ base_to_add_hom (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun e j => e _ (Ideal.subset_span ⟨j, rfl⟩), fun e f m => ?_⟩
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨j, rfl⟩ := m
    exact e j
  | zero => simp
  | add f g _ _ a b => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  | smul c f m a =>
    simp only [smul_eq_mul, pderiv_mul, eval₂_add, eval₂_mul, h.2 f m, mul_zero, zero_add, mul_assoc, ← Finset.mul_sum, a]

theorem gen_comp_subset {G : J → exponential_map_posdef N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : is_pull_family (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ base_to_add_hom (gen (span_2 φ G)) (RingHom.id ℂ) x ↔ w ∈ base_to_add_hom (gen G) φ x := by
  have h1 := (gen_specialization_iff G φ x).1 h
  rw [tangent_space_iff_jacobian_kernel h, tangent_space_iff_jacobian_kernel ((gen_specialization_iff (span_2 φ G) (RingHom.id ℂ) x).2 ⟨h1.1, fun j => by rw [span_2, MvPolynomial.map_id]; exact h1.2 j⟩)]
  simp only [span_2, pderiv_map, eval₂_map, RingHom.id_comp]

theorem eval_compose_ring_hom_id_eq_eval (P : algebraic_patch_data σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (i : Fin σ.r) :
    (P.span_2 φ).scaled_y0 (RingHom.id ℂ) β x i = P.scaled_y0 φ β x i := by
  ext j
  simp only [algebraic_patch_data.scaled_y0, algebraic_patch_data.span_2, eval₂_map, RingHom.id_comp]

theorem comp_gen_ring_hom_compatibility_3 (P : algebraic_patch_data σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (w) :
    (P.span_2 φ).eval_2 (RingHom.id ℂ) β x w = P.eval_2 φ β x w := by
  simp only [algebraic_patch_data.eval_2, algebraic_patch_data.span_2, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map, RingHom.id_comp]

variable [Algebra k ℂ] [Algebra k A] [Fintype J] [Fintype J'] {u u' : ℕ} {θ : V_sum σ.N' J'} {ϑ : multilinear_map_type σ J'}
  {ν : (J' → hermitian_complex_structure σ.N') → algebraic_patch_data σ ℂ → ℝ} {G : J → exponential_map_posdef σ.N A} {G' : J' → exponential_map_posdef σ.N' A} {P : algebraic_patch_data σ A}

def term_mul (ϑ : multilinear_map_type σ J') (δ : Fin p → Derivation k A A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A) (φ : A →ₐ[k] ℂ) (j : ℕ) :
    MultilinearMap ℂ (fun _ : Fin j => Fin p → ℂ) lp_two_complex := (ϑ (span_2 (φ : A →+* ℂ) G') (P.span_2 (φ : A →+* ℂ)) j).compLinearMap
  fun _ => Fintype.linearCombination ℂ fun a => span_2 (φ : A →+* ℂ) fun j => extend_derivation_to_poly (δ a) (G' j)

omit [Fintype J'] in
theorem multilinear_map_eq_simplified (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) {j : ℕ} (v : Fin j → Fin p → ℂ) :
    term_mul ϑ δ G' P φ j v = iterate_bounded_function_transfer ϑ δ G' P φ v := rfl

theorem analytic_derivative_identity (co : triviality_implies_triviality) (S : iterative_bound_structure k u u' θ ϑ ν G G' P) {U : Set (Fin q → ℂ)} {Φ : (Fin q → ℂ) → A →ₐ[k] ℂ}
    (o : IsOpen U) (and_of_pred : ∀ x, AnalyticOnNhd ℂ (fun w => Φ w x) U) :
    covering_structure U (fun w => span_2 (Φ w : A →+* ℂ) G) (fun w => span_2 (Φ w : A →+* ℂ) G') (fun w => P.span_2 (Φ w : A →+* ℂ)) ∧
      ∀ (δ : Fin p → Derivation k A A) w (j : ℕ) (v : Fin j → Fin q → ℂ) (c : Fin j → Fin p → ℂ),
        (∀ i x, fderiv ℂ (fun w' => Φ w' x) w (v i) = ∑ a, c i a * Φ w (δ a x)) →
        iterate_system ϑ (fun w => span_2 (Φ w : A →+* ℂ) G') (fun w => P.span_2 (Φ w : A →+* ℂ)) w v = iterate_bounded_function_transfer ϑ δ G' P (Φ w) c :=
  ⟨(co q k A J J' U Φ o and_of_pred).2 σ G G' P S.base S.top S.patch, fun δ w j v c h => congrArg
    (fun t => ϑ (span_2 (Φ w : A →+* ℂ) G') (P.span_2 (Φ w : A →+* ℂ)) j t) (_root_.funext fun i =>
    ((co q k A J' J' U Φ o and_of_pred).1 _ _ _ 0 0 G' S.top).2.2 p δ (c i) w (v i) (h i))⟩

theorem map_ne_zero_2 (co : triviality_implies_triviality) (S : iterative_bound_structure k u u' θ ϑ ν G G' P) (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) :
    iterate_bounded_function_transfer ϑ δ G' P φ ![] ≠ 0 := fun z => by
  obtain ⟨c, e⟩ := analytic_derivative_identity (p := p) (q := 0) co S (Φ := fun _ => φ) isOpen_univ fun _ => analyticOnNhd_const
  obtain ⟨x, β, w, h1, h2, h3⟩ := S.ne φ
  exact h3 ((comp_gen_ring_hom_compatibility_3 P _ β x w).symm.trans (S.iter.ne 0 _ _ _ _ c 0 trivial ((e δ 0 0 ![] ![] fun i => i.elim0).trans z) x
    ((gen_specialization_iff G' _ x).1 h1) β w fun a => (gen_comp_subset h1 _).2 (h2 a)))

end ideal_saturation_main_theorems.tangent_space_analytic_derivative
