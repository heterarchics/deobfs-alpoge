import Proofs.linear_system_lifting_chain
import Proofs.mv_polynomial_l1_norm

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One bounded_height_framework.V.algebraic_independence_bounding.polynomial_l1_norm_height
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

namespace variable_type_substitution

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : system_data σ r} {c₀ : 𝓛.γ → F}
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

def mvpolynomial_variable_map (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : sum_type_construction 𝓛 s r' Ξ →
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (substitution_polynomial 𝒩 nm) (X ∘ .inr))

theorem map_commutes_with_extract {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : matrix_data_bundle ι s s' r' S)
    (k : extended_index_type_height_bound_main_4 ι s s' r') :
    build_triple (z.map f) k = f (build_triple z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem ball_containment_for_substitution_polynomial (k : extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') :
    main_estimates_and_descent 1 (substitution_polynomial 𝒩 nm k) := by
  unfold substitution_polynomial
  cases build_triple 𝒩.name k with
  | none => exact of_zero_x 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [height_variable_polynomial_height_bounds_3 _, of_zero_x 1]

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
    aeval (Sum.elim d (w ∘ nm)) (aeval (mvpolynomial_variable_map 𝒩 nm) H) =
      aeval (sum_elim_three_way 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [mvpolynomial_variable_map, sum_elim_three_way]
  · simp [mvpolynomial_variable_map, sum_elim_three_way, aeval_linear_polynomial_variable_substitution_transfer hn]
  · simp [mvpolynomial_variable_map, sum_elim_three_way]

theorem degree_lower_bounds (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ combined_degree_bound_height_bound_main_4 N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ combined_degree_bound_height_bound_main_4 N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ combined_degree_bound_height_bound_main_4 N g W D l' := by
  unfold combined_degree_bound_height_bound_main_4 aux_bound_ng
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : lifting_data_structure_implication_chain_lifting 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (sum_type_construction 𝓛 s r' Ξ) ℤ} (hP : main_estimates_and_descent b P) (hQ : main_estimates_and_descent b Q)
    (hb : 2 * (b + 1) ≤ combined_degree_bound_height_bound_main_4 (card σ + r) g W D l')
    (h0 : aeval (sum_elim_three_way 𝓛 c₀ (normalize_matrix_ratios 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (sum_elim_three_way 𝓛 c₀ (normalize_matrix_ratios 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (sum_elim_three_way 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (sum_elim_three_way 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : main_estimates_and_descent (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ grade_additivity_sum hP (height_bound_neg hQ)
  have hS := height_aeval hB (mvpolynomial_variable_map 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [height_variable_polynomial_height_bounds_3 _, ball_containment_for_substitution_polynomial k, height_variable_polynomial_height_bounds_3 _]
  have := hI _ (height_le_mono (by rw [mul_one]; omega) hS) (by
    rw [aeval_composition_law_variable_substitution_transfer h.named, h.names, map_sub, h0, sub_self])
  rw [aeval_composition_law_variable_substitution_transfer h.named, map_sub] at this
  exact sub_eq_zero.mp this

def variable_inclusion_map_substitution_polynomial_construction {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → sum_type_construction 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_rename_eq_eval_substitution_polynomial_construction {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : matrix_data_bundle (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (sum_elim_three_way 𝓛 d w t) (rename (variable_inclusion_map_substitution_polynomial_construction j) P) = eval_split_vars_hom d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem global_map (h : lifting_data_structure_implication_chain_lifting 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
        (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : main_estimates_and_descent 2 (if a = b then 1 else 0 : MvPolynomial (sum_type_construction 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using height_C_polynomial_l1_norm_height (σ := sum_type_construction 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num),
                 of_zero_x 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (valuation_mul_mem (height_variable_polynomial_height_bounds_3 _) (height_variable_polynomial_height_bounds_3 _)) hC (degree_lower_bounds g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [sum_elim_three_way, build_triple, normalize_matrix_ratios, h.point.dual, hab, this]
      · simp [sum_elim_three_way, build_triple, normalize_matrix_ratios, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [sum_elim_three_way, build_triple] using h1

theorem transformed_matrix (h : lifting_data_structure_implication_chain_lifting 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : main_estimates_and_descent g R) (col : κ → extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') (u : κ → F)
    (hu : ∑ l, eval_split_vars_hom c₀ (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, build_triple (normalize_matrix_ratios 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, eval_split_vars_hom c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * build_triple (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : matrix_data_bundle (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (sum_elim_three_way 𝓛 d w t) (∑ l, rename (variable_inclusion_map_substitution_polynomial_construction (s := s) (r' := r') (Ξ := Ξ) j)
          (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, eval_split_vars_hom d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * build_triple w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aeval_rename_eq_eval_substitution_polynomial_construction]
    rfl
  have hB := sum_polynomial_norm_height_bounds Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    valuation_mul_mem (height_rename_preserves (degree_pderiv hR (.inr l))
        (variable_inclusion_map_substitution_polynomial_construction (s := s) (r' := r') (Ξ := Ξ) j))
      (valuation_mul_mem (height_variable_polynomial_height_bounds_3 (.inr (.inl (.inl (j l))) : sum_type_construction 𝓛 s r' Ξ))
          (height_variable_polynomial_height_bounds_3 (.inr (.inl (col l)) : sum_type_construction 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (of_zero_x _) (degree_lower_bounds g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem matrix_image (h : lifting_data_structure_implication_chain_lifting 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (boolean_component_weight : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (sum_type_construction 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : matrix_data_bundle (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (sum_elim_three_way 𝓛 d w t) M.det = (Matrix.of fun i j =>
          Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (height_le_mono (by omega) (height_variable_polynomial_height_bounds_3 _))
        (height_le_mono (by omega) (gheight_matrix_det M fun _ _ => height_variable_polynomial_height_bounds_3 _))
    (degree_lower_bounds g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact boolean_component_weight (nm p)

end variable_type_substitution

theorem tangent_space_lifting_property_holds : variable_type_substitution := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h hI boolean_component_weight
  refine ⟨fun a b => variable_type_substitution.global_map h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
      fun a i hi => ?_,
    variable_type_substitution.matrix_image h hI boolean_component_weight⟩
  · exact variable_type_substitution.transformed_matrix h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact variable_type_substitution.transformed_matrix h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.shift_le_x a).1 i) fun _ => rfl
  · exact variable_type_substitution.transformed_matrix h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact variable_type_substitution.transformed_matrix h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.shift_le_x a).2 i hi) fun _ => rfl

end bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

private theorem degree_preserved_under_rename_bounded_height_main_theorem {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) : main_estimates_and_descent g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem subst_rename_sum_elim_commute_implication_chain_lifting {σ γ γ' : Type} {r : ℕ} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r)) P) =
      rename Sum.inl (subst c P) := by
  simp only [subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem subst_rename_inl_eq_subst {ι γ γ' : Type} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) = subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι F) =
      Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [subst, aeval_rename, h]

private theorem aeval_subst_composition {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = eval_split_vars_hom c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = eval_split_vars_hom c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [eval_split_vars_hom]
    · rintro (k | l) <;> simp [eval_split_vars_hom]
  exact RingHom.congr_fun h P

private theorem pderiv_rename_inl_zero_implication_chain_lifting {σ ν : Type} (Q : MvPolynomial σ F) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem no_common_zero_property_holds : no_common_zero_property := by
  intro σ γ' _ _ r g 𝓛 F _ c₀
    c' x V A hS hA
  classical
  have hF : ∀ l, subst (Sum.elim c₀ c') (extended_polynomial_rename 𝓛 γ' (.inl l)) =
      rename Sum.inl (subst c₀ (𝓛.R l)) :=
    fun l => subst_rename_sum_elim_commute_implication_chain_lifting c₀ c' (𝓛.R l)
  have hG : ∀ i, subst (Sum.elim c₀ c') (extended_polynomial_rename 𝓛 γ' (.inr i)) = subst c₀ (𝓛.ρ i) :=
    fun i => subst_rename_inl_eq_subst c₀ c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact degree_preserved_under_rename_bounded_height_main_theorem (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact degree_preserved_under_rename_bounded_height_main_theorem (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, aeval_subst_composition]
      exact hA.zero i
  · intro v boolean_component_weight hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact boolean_component_weight _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, pderiv_rename_inl_zero_implication_chain_lifting] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have det_bound_divisibility := hA.h_det_ne_zero_3
      rw [jacobian_matrix_outside_set, AlgHom.map_det] at det_bound_divisibility
      by_contra kernel_nonzero
      refine det_bound_divisibility (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, kernel_nonzero, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One
open Fintype (card)
open bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

namespace combined_hypotheses_b

private theorem aeval_split_sum_elim {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : eval_split_vars_hom c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def sum_type_reassoc {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem rational_function_specialization_lemma (hB : polynomial_l1_norm_height) (hIQ : denominator_clearing_height) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (m e : ℕ) (supported_by_K_only : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (h_q_comp_co : q ∘ co = x)
    (hsym : ∀ f, main_estimates_and_descent e (num f) ∧ main_estimates_and_descent e (den f) ∧ eval_split_vars_hom (Sum.elim supported_by_K_only c') x (den f) ≠ 0 ∧
      eval_split_vars_hom (Sum.elim supported_by_K_only c') x (den f) * q (sym f) = eval_split_vars_hom (Sum.elim supported_by_K_only c') x (num f))
    (hunit : ∀ f, IsUnit (eval_split_vars_hom cS (v ∘ co) (den f)) ∧
      v (sym f) * eval_split_vars_hom cS (v ∘ co) (den f) = eval_split_vars_hom cS (v ∘ co) (num f))
    (h_cubic_bound_2 : ∀ h, main_estimates_and_descent (2 * (m + 1) * (card Ψ * e + 1)) h → eval_split_vars_hom (Sum.elim supported_by_K_only c') x h = 0 →
      eval_split_vars_hom cS (v ∘ co) h = 0) :
    algebraic_specialization_preservation m (Sum.elim supported_by_K_only (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB m e ((κ ⊕ γ') ⊕ ι) Ψ F S (Sum.elim (Sum.elim supported_by_K_only c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← aeval_split_sum_elim, ← aeval_split_sum_elim]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← aeval_split_sum_elim, ← aeval_split_sum_elim, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← aeval_split_sum_elim] at h0 ⊢
      exact h_cubic_bound_2 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim supported_by_K_only c') x) (q ∘ sym) ∘ sum_type_reassoc =
      Sum.elim supported_by_K_only (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun h_q_comp_co l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ sum_type_reassoc =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : main_estimates_and_descent m (rename (sum_type_reassoc (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) m m h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem name_elim_composition_identity (hB : polynomial_l1_norm_height) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : system_data σ r} {c₀ : 𝓛.γ → F} {𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ}
    {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (h_good_regime : lifting_data_structure_implication_chain_lifting 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (h_q_comp_co : q ∘ co = x)
    (h_cubic_bound_2 : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := combined_degree_bound_height_bound_main_4 (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, combined_degree_bound_height_bound_main_4]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → main_estimates_and_descent a P →
      main_estimates_and_descent b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), main_estimates_and_descent 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg matrix_data_bundle.x h_good_regime.names) l
  have q_ne_zero_2 : q (co l) = x l := congrFun h_q_comp_co l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact q_ne_zero_2.trans hx.symm
    have := h_cubic_bound_2 _ (mono _ 1 m (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := h_good_regime.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : main_estimates_and_descent m P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : main_estimates_and_descent 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have bound_add_diophantine_approximation_bounds_7 : main_estimates_and_descent 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 m hF bound_add_diophantine_approximation_bounds_7
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans q_ne_zero_2.symm)
    have := h_cubic_bound_2 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end combined_hypotheses_b

open combined_hypotheses_b in
theorem main_theorem_combined_hypotheses_b : combined_hypotheses_b := by
  intro hB hIQ hE hC h_module_ext hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 F _ c₀
    𝒩 𝓜 I c' valuation_ratio_of_bases x V A ν q num den co sym hM
    h_q_comp_co h_good_regime hsym S _ c T Θ v hI hP hT hunit h_cubic_bound_2
  have eval_consistency := rational_function_specialization_lemma hB hIQ (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') e c₀ c' x
      (c ∘ valuation_ratio_of_bases) q v co sym num den
    h_q_comp_co hsym hunit h_cubic_bound_2
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (name_elim_composition_identity hB h_good_regime h_q_comp_co eval_consistency (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ valuation_ratio_of_bases ∘ Sum.inl) T v h_good_regime eval_consistency hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ valuation_ratio_of_bases ∘ Sum.inl) v h_good_regime eval_consistency hu,
    h_module_ext hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ valuation_ratio_of_bases ∘ Sum.inl) v h_good_regime eval_consistency hu⟩

end bounded_height_framework.field_jacobian_criterion_main.auxiliary_structure_system_frame

end
