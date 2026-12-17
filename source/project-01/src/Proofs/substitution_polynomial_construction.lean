import Proofs.solution_lifting_property
import Proofs.mv_polynomial_l1_norm

noncomputable section
namespace bounded_height_framework_2.field_jacobian_criterion_main.cone_data_transcendence_cone_existence
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.One bounded_height_framework_2.V.primcodable_structure.polynomial_l1_norm_height
open Fintype (card)
open bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.matrix_word_data
variable {F : Type} [Field F]

namespace tangent_space_property

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : system_data σ r} {c₀ : 𝓛.γ → F}
  {𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev variable_type_substitution_polynomial_construction (𝓛 : system_data σ r) (s r' : ℕ) (Ξ : Type) : Type := 𝓛.γ ⊕ (extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def eval_variable_type (𝓛 : system_data σ r) {S : Type} (d : 𝓛.γ → S) (w : matrix_data_bundle (σ ⊕ Fin r) s 𝓛.s r' S) (t : Ξ → S) :
    variable_type_substitution_polynomial_construction 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (build_triple w) t)

open Classical in
def substitution_polynomial (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (build_triple 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def extended_substitution_polynomial (𝒩 : auxiliary_structure_hensel_lift_main_2 σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : variable_type_substitution_polynomial_construction 𝓛 s r' Ξ → MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (substitution_polynomial 𝒩 nm) (X ∘ .inr))

theorem map_commutes_with_extract {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : matrix_data_bundle ι s s' r' S) (k : extended_index_type_height_bound_main_4 ι s s' r') :
    build_triple (z.map f) k = f (build_triple z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem substitution_polynomial_degree_bound (k : extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') : bounded_height_number_field_conditions 1 (substitution_polynomial 𝒩 nm k) := by
  unfold substitution_polynomial
  cases build_triple 𝒩.name k with
  | none => exact coeff_bound_zero_coefficient_bound_shift 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [coeff_bound_variable_coefficient_bound_shift _, coeff_bound_zero_coefficient_bound_shift 1]

theorem aeval_substitution_polynomial (hn : ∀ k φ, build_triple 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type} [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (substitution_polynomial 𝒩 nm k) = build_triple (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [map_commutes_with_extract]
  unfold substitution_polynomial
  cases hk : build_triple 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply, hφ.choose_spec]

theorem aeval_composition_substitution_substitution_polynomial_construction (hn : ∀ k φ, build_triple 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type} [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (variable_type_substitution_polynomial_construction 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (extended_substitution_polynomial 𝒩 nm) H) =
      aeval (eval_variable_type 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [extended_substitution_polynomial, eval_variable_type]
  · simp [extended_substitution_polynomial, eval_variable_type, aeval_substitution_polynomial hn]
  · simp [extended_substitution_polynomial, eval_variable_type]

theorem degree_lower_bounds (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ combined_degree_bound_height_bound_main_4 N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ combined_degree_bound_height_bound_main_4 N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ combined_degree_bound_height_bound_main_4 N g W D l' := by
  unfold combined_degree_bound_height_bound_main_4 aux_bound_ng
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : lifting_data_height_bound_main_4 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (variable_type_substitution_polynomial_construction 𝓛 s r' Ξ) ℤ} (hP : bounded_height_number_field_conditions b P) (hQ : bounded_height_number_field_conditions b Q)
    (hb : 2 * (b + 1) ≤ combined_degree_bound_height_bound_main_4 (card σ + r) g W D l')
    (h0 : aeval (eval_variable_type 𝓛 c₀ (build_normalized_data 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (eval_variable_type 𝓛 c₀ (build_normalized_data 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (eval_variable_type 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (eval_variable_type 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : bounded_height_number_field_conditions (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ degree_add_height_degree_bounds_2 hP (degree_neg_height_degree_bounds_2 hQ)
  have hS := height_aeval hB (extended_substitution_polynomial 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [coeff_bound_variable_coefficient_bound_shift _, substitution_polynomial_degree_bound k, coeff_bound_variable_coefficient_bound_shift _]
  have := hI _ (poly_degree_monotone_algebraic_independence_bounding (by rw [mul_one]; omega) hS) (by
    rw [aeval_composition_substitution_substitution_polynomial_construction h.named, h.names, map_sub, h0, sub_self])
  rw [aeval_composition_substitution_substitution_polynomial_construction h.named, map_sub] at this
  exact sub_eq_zero.mp this

def variable_inclusion_map_substitution_polynomial_construction {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → variable_type_substitution_polynomial_construction 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_rename_commutes_substitution_polynomial_construction {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : matrix_data_bundle (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (eval_variable_type 𝓛 d w t) (rename (variable_inclusion_map_substitution_polynomial_construction j) P) = ring_hom_from_pq d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P) (funext fun i => by rcases i with k | l <;> rfl)

theorem global_map (h : lifting_data_height_bound_main_4 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm))) (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : bounded_height_number_field_conditions 2 (if a = b then 1 else 0 : MvPolynomial (variable_type_substitution_polynomial_construction 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using height_C_polynomial_l1_norm_height (σ := variable_type_substitution_polynomial_construction 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num), coeff_bound_zero_coefficient_bound_shift 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift _) (coeff_bound_variable_coefficient_bound_shift _)) hC (degree_lower_bounds g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [eval_variable_type, build_triple, build_normalized_data, h.point.dual, hab, this]
      · simp [eval_variable_type, build_triple, build_normalized_data, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [eval_variable_type, build_triple] using h1

theorem base_to_add_hom (h : lifting_data_height_bound_main_4 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r) (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : bounded_height_number_field_conditions g R) (col : κ → extended_index_type_height_bound_main_4 (σ ⊕ Fin r) s 𝓛.s r') (u : κ → F)
    (hu : ∑ l, ring_hom_from_pq c₀ (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, build_triple (build_normalized_data 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, ring_hom_from_pq c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * build_triple (𝒩.name.map fun o => o.elim 0 v) (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : matrix_data_bundle (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T),
      aeval (eval_variable_type 𝓛 d w t) (∑ l, rename (variable_inclusion_map_substitution_polynomial_construction (s := s) (r' := r') (Ξ := Ξ) j) (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, ring_hom_from_pq d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * build_triple w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aeval_rename_commutes_substitution_polynomial_construction]
    rfl
  have hB := order_bound_sum Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    coeff_bound_mul_coefficient_bound_shift (height_rename_height_degree_bounds_2 (degree_pderiv hR (.inr l)) (variable_inclusion_map_substitution_polynomial_construction (s := s) (r' := r') (Ξ := Ξ) j))
      (coeff_bound_mul_coefficient_bound_shift (coeff_bound_variable_coefficient_bound_shift (.inr (.inl (.inl (j l))) : variable_type_substitution_polynomial_construction 𝓛 s r' Ξ)) (coeff_bound_variable_coefficient_bound_shift (.inr (.inl (col l)) : variable_type_substitution_polynomial_construction 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (coeff_bound_zero_coefficient_bound_shift _) (degree_lower_bounds g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem matrix_image (h : lifting_data_height_bound_main_4 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : algebraic_specialization_preservation (combined_degree_bound_height_bound_main_4 (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (ratio_le_sum_cross : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (variable_type_substitution_polynomial_construction 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b => .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : matrix_data_bundle (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T),
      aeval (eval_variable_type 𝓛 d w t) M.det = (Matrix.of fun i j => Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (poly_degree_monotone_algebraic_independence_bounding (by omega) (coeff_bound_variable_coefficient_bound_shift _)) (poly_degree_monotone_algebraic_independence_bounding (by omega) (height_matrix_det_bound M fun _ _ => coeff_bound_variable_coefficient_bound_shift _))
    (degree_lower_bounds g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact ratio_le_sum_cross (nm p)

end tangent_space_property

theorem restates_det_is_unit : tangent_space_property := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h hI ratio_le_sum_cross
  refine ⟨fun a b => tangent_space_property.global_map h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_, fun a i hi => ?_,
    tangent_space_property.matrix_image h hI ratio_le_sum_cross⟩
  · exact tangent_space_property.base_to_add_hom h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a))) (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact tangent_space_property.base_to_add_hom h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.shift_le_x a).1 i) fun _ => rfl
  · exact tangent_space_property.base_to_add_hom h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact tangent_space_property.base_to_add_hom h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l)) ((h.point.shift_le_x a).2 i hi) fun _ => rfl

end bounded_height_framework_2.field_jacobian_criterion_main.cone_data_transcendence_cone_existence
