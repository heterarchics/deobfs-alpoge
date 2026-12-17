import Proofs.bounded_height_lifting
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
open bounded_height_framework MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding witt_vector_height_assembly.step_finite_decomposition witt_vector_height_assembly.hensel_lift_transcendence
open Fintype (card)

namespace tangent_and_span_property

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : system_data σ r}
  {𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev sum_type_construction (𝓛 : system_data σ r) (s r' : ℕ) (Ξ : Type) : Type :=
  𝓛.γ ⊕ (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def sum_elim_three_way (𝓛 : system_data σ r) {S : Type} (d : 𝓛.γ → S) (w : matrix_data_bundle (σ ⊕ Fin r) s 𝓛.s r' S)
    (t : Ξ → S) :
    sum_type_construction 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (build_triple w) t)

open Classical in
def substitution_polynomial (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (build_triple 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def alg_hom_evaluation_map (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : sum_type_construction 𝓛 s r' Ξ →
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (substitution_polynomial 𝒩 nm) (X ∘ .inr))

theorem map_commutes_with_extract {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : matrix_data_bundle ι s s' r' S)
    (k : extended_index_type_height_bound_main_4 ι s s' r') :
    build_triple (z.map f) k = f (build_triple z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem degree_one_polynomial (k : extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') :
    main_estimates_and_descent 1 (substitution_polynomial 𝒩 nm k) := by
  unfold substitution_polynomial
  cases build_triple 𝒩.name k with
  | none => exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _, height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x 1]

theorem aeval_linear_polynomial_variable_substitution_transfer (hn : ∀ k φ, build_triple 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (substitution_polynomial 𝒩 nm k) =
        build_triple (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [map_commutes_with_extract]
  unfold substitution_polynomial
  cases hk : build_triple 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply,
        hφ.choose_spec]

theorem aeval_composition_law_variable_substitution_transfer (hn : ∀ k φ, build_triple 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (sum_type_construction 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (alg_hom_evaluation_map 𝒩 nm) H) =
      aeval (sum_elim_three_way 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [alg_hom_evaluation_map, sum_elim_three_way]
  · simp [alg_hom_evaluation_map, sum_elim_three_way, aeval_linear_polynomial_variable_substitution_transfer hn]
  · simp [alg_hom_evaluation_map, sum_elim_three_way]

theorem degree_lower_bounds (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ combined_degree_bound_height_bound_main_4 N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ combined_degree_bound_height_bound_main_4 N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ combined_degree_bound_height_bound_main_4 N g W D l' := by
  unfold combined_degree_bound_height_bound_main_4 aux_bound_ng
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → ℚ}
  {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : solution_structure_bounded_height_main_theorem 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (sum_type_construction 𝓛 s r' Ξ) ℤ} (hP : main_estimates_and_descent b P) (hQ : main_estimates_and_descent b Q)
    (hb : 2 * (b + 1) ≤ combined_degree_bound_height_bound_main_4 (card σ + r) g W D l')
    (h0 : aeval (sum_elim_three_way 𝓛 𝓛.c (data_structure_from_components 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (sum_elim_three_way 𝓛 𝓛.c (data_structure_from_components 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (sum_elim_three_way 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (sum_elim_three_way 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : main_estimates_and_descent (b + 1) (P - Q) := sub_eq_add_neg P Q ▸
      height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.add_preserves_height_bound hP (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.neg_preserves_height_bound hQ)
  have hS := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.aeval_polynomial_norm_height_bounds hB (alg_hom_evaluation_map 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _, degree_one_polynomial k,
        height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _]
  have := hI _ (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by rw [mul_one]; omega) hS) (by
    rw [aeval_composition_law_variable_substitution_transfer h.named, h.names, map_sub, h0, sub_self])
  rw [aeval_composition_law_variable_substitution_transfer h.named, map_sub] at this
  exact sub_eq_zero.mp this

def variable_inclusion_map_substitution_polynomial_construction {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → sum_type_construction 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_rename_composition {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : matrix_data_bundle (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (sum_elim_three_way 𝓛 d w t) (rename (variable_inclusion_map_substitution_polynomial_construction j) P) = mv_polynomial_eval_hom_multivariate_polynomial_homogeneous d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem global_map (h : solution_structure_bounded_height_main_theorem 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
      (.inl (𝒩.ε b)) a = if a = b then 1 else 0 := by
  have hC : main_estimates_and_descent 2 (if a = b then 1 else 0 : MvPolynomial (sum_type_construction 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (σ := sum_type_construction 𝓛 s r' Ξ)
                 (g := 2) (m := 1) (by norm_num),
                 height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _)
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _)) hC (degree_lower_bounds g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [sum_elim_three_way, build_triple, data_structure_from_components, h.point.dual, hab, this]
      · simp [sum_elim_three_way, build_triple, data_structure_from_components, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [sum_elim_three_way, build_triple] using h1

theorem derivative_assignment (h : solution_structure_bounded_height_main_theorem 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : main_estimates_and_descent g R) (col : κ → extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') (u : κ → ℚ)
    (hu : ∑ l, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous 𝓛.c (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, build_triple (data_structure_from_components 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * build_triple (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : matrix_data_bundle (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (sum_elim_three_way 𝓛 d w t)
        (∑ l, rename (variable_inclusion_map_substitution_polynomial_construction (s := s) (r' := r') (Ξ := Ξ) j) (pderiv (.inr l) R) *
            (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, mv_polynomial_eval_hom_multivariate_polynomial_homogeneous d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * build_triple w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aeval_rename_composition]
    rfl
  have hB := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_rename_preserves
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.degree_pderiv hR (.inr l))
        (variable_inclusion_map_substitution_polynomial_construction (s := s) (r' := r') (Ξ := Ξ) j))
      (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_mul_polynomial_l1_norm_height (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable (.inr
          (.inl (.inl (j l))) : sum_type_construction 𝓛 s r' Ξ))
          (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable (.inr (.inl (col l)) : sum_type_construction 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _) (degree_lower_bounds g W D l'
      hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem matrix_image (h : solution_structure_bounded_height_main_theorem 𝓛 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim 𝓛.c (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (boolean_component_weight : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (sum_type_construction 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : matrix_data_bundle (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T), aeval (sum_elim_three_way 𝓛 d w t) M.det =
          (Matrix.of fun i j => Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
        (by omega) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _))
        (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
            (by omega) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.gheight_matrix_det M fun _ _ =>
                height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _))
    (degree_lower_bounds g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact boolean_component_weight (nm p)

end tangent_and_span_property

theorem main_result_16 : tangent_and_span_property := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c v h hI boolean_component_weight
  refine ⟨fun a b => tangent_and_span_property.global_map h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
    fun a i hi => ?_, tangent_and_span_property.matrix_image h hI boolean_component_weight⟩
  · exact tangent_and_span_property.derivative_assignment h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact tangent_and_span_property.derivative_assignment h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.shift_le_x a).1 i) fun _ => rfl
  · exact tangent_and_span_property.derivative_assignment h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact tangent_and_span_property.derivative_assignment h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.shift_le_x a).2 i hi) fun _ => rfl

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.matrix_word_data
