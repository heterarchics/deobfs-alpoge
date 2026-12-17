module

public import Proofs.fiber_extension_refinement
public import Proofs.entropy_gaussian_kernel_identities

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M]
  [Fintype Q] [Fintype ι] [Fintype κ]

def pair_to_triple (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def one_point_to_sign_map (N' M : Type) [Fintype N'] [Fintype M] (q : Q → euclidean_plane) (δ : ℝ) : weighted_family (N' × Unit) :=
  (weighted_family.pair_bounded N').mul (constant_kernel_construction M q δ)

def pushforward_compatibility_delta_kernel_encoding (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → euclidean_plane) (δ : ℝ) (e' : weighted_family B)
    (e : weighted_family A) : Prop :=
  (push (e'.mul (weighted_family.pair_bounded N)) (pair_to_triple φ)).structure_dominance_transitive_closure (e.mul (one_point_to_sign_map N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem injective_map_preserves_injectivity_delta_kernel_encoding {φ : B × N → A × N'} (hφ : Function.Injective φ) :
    Function.Injective (pair_to_triple φ) := by
  intro β β' h
  simp only [pair_to_triple, Prod.mk.injEq] at h
  exact hφ (Prod.ext h.1 h.2.1)

omit [Fintype A] [Fintype B] in
theorem approximate_embedding_main {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → euclidean_plane)
    {δ : ℝ}
    {e' : weighted_family B} {e : weighted_family A} {ψ' ψ} (coroot_commutes_with_other_e : delta_function_structure e' ψ') (he : delta_function_structure e ψ)
    (h_psi_injective : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (almost_every : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.kronecker_delta_index ≤ e.kronecker_delta_index + δ) : pushforward_compatibility_delta_kernel_encoding φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (one_point_to_sign_map N' M q δ)).X l :=
    fun β => Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have h_char_unique : ∀ β β', (∀ l, (e.mul (one_point_to_sign_map N' M q δ)).d l = 0 → χ β l = χ β' l) →
      β = β' :=
    fun β β' h => hφ (Prod.ext (h_psi_injective _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine push_preserves_relation_delta_kernel_encoding (injective_map_preserves_injectivity_delta_kernel_encoding hφ) (coroot_commutes_with_other_e.mul (delta_function_structure.pair_bounded N)) χ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (l | ⟨⟩ | o) x
    exacts [he.wt l x, rfl, rfl]
  · intro β
    simp [χ, pair_to_triple, one_point_to_sign_map, weighted_family.mul, he.one, weighted_family.pair_bounded, constant_kernel_construction]
  · rintro ⟨α, n', ⟨⟩⟩ x' β₀ hx h0
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hx
    obtain ⟨h₃, h₄⟩ := mul_ne_zero_iff.1 h₂
    have hψ := he.nonzero_implies_psi h₁
    have hn := congrFun ((delta_function_structure.pair_bounded N').nonzero_implies_psi h₃) ()
    have hu : ∀ u v : Option Q, @Eq M (x' (.inr (.inr u))) (x' (.inr (.inr v))) := by
      simpa [constant_kernel_construction] using h₄
    have hα : α = (φ β₀).1 :=
      h_psi_injective _ _ fun l hl => (congrFun hψ l).symm.trans (h0 (.inl l) hl)
    have hn' : n' = (φ β₀).2 := hn.symm.trans (h0 (.inr (.inl ())) rfl)
    subst hα hn'
    refine ⟨β₀, rfl, funext ?_⟩
    rintro (l | ⟨⟩ | o)
    · exact congrFun hψ l
    · exact h0 _ rfl
    · exact (hu o none).trans (h0 (.inr (.inr none)) rfl)
  · rintro (l | ⟨⟩)
    · rcases almost_every l with hl | ⟨⟨p, hp⟩, -⟩
      exacts [.inl hl, .inr ⟨.inr (.inr (some p)), hp⟩]
    · exact .inl rfl
  · rintro (l | ⟨⟩) β β' h
    · rcases almost_every l with hl | ⟨⟨p, hp⟩, hl⟩
      · obtain rfl := h_char_unique β β' fun l' hl' => h l' (hl'.trans hl.symm)
        rfl
      · exact hl β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · obtain rfl := h_char_unique β β' h
      rfl
  · simpa [one_point_to_sign_map, weighted_family.mul, weighted_family.pair_bounded, constant_kernel_construction] using hw

theorem of_A_is_zero (A : Type) [Fintype A] : (weighted_family.pair_bounded A).max_distance = 0 := by
  simp [weighted_family.max_distance, weighted_family.pair_bounded]

private theorem bounded_q_implies_norm_bound {q : Q → euclidean_plane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    (δ : ℝ) :
    (one_point_to_sign_map N' M q δ).max_distance ≤ R := by
  rw [one_point_to_sign_map, weighted_family.mul_weight_eq_max, of_A_is_zero]
  exact max_le hR (Real.iSup_le (bounded_weight_component_norm hR hq δ) hR)

theorem matrix_extremal_value_bound (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → euclidean_plane} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → weighted_family B} {a' : ι → weighted_family B} {b : κ → weighted_family A}
    {a : ι → weighted_family A} (hb : ∀ k, pushforward_compatibility_delta_kernel_encoding φ M q δ (b' k) (b k))
    (ha : ∀ i, pushforward_compatibility_delta_kernel_encoding φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).max_distance ≤ R)
    (ra' : ∀ i, (a' i).max_distance ≤ R)
    (bool_flag_fin4 : ∀ k, (b k).max_distance ≤ R) (valuation_subalgebra_aeval : ∀ i, (a i).max_distance ≤ R) (m : Matrix κ ι ℚ) :
    (onepoint_action 1 b' a' m).ex F 1 ≤ (onepoint_action 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) +
        2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  classical
  have hN : ∀ _ : Unit, (weighted_family.pair_bounded N).max_distance ≤ R := fun _ => (of_A_is_zero N).trans_le hR
  have hP : ∀ _ : Unit, (one_point_to_sign_map N' M q δ).max_distance ≤ R := fun _ => bounded_q_implies_norm_bound hR hq δ
  have hp : (onepoint_action 1 (fun _ : Unit => one_point_to_sign_map N' M q δ) (fun _ : Unit => one_point_to_sign_map N' M q δ)
      1).ex F 1 ≤
      Real.exp (2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) := by
    rw [matrix_form_unit_reduction, one_point_to_sign_map, ex_mul_multiplicativity, bilinear_form_trivial_expectation F zero_le_one, one_mul]
    exact (gaussian_kernel_self_pair_bound F (s := 1) (M := M) hR hq δ one_pos).trans_eq (by simp)
  obtain ⟨h1, -⟩ := comparison_of_expressions_under_norm_bounds F one_pos b' a' m (fun _ : Unit => weighted_family.pair_bounded N)
    (fun _ : Unit => weighted_family.pair_bounded N) 1 hR rb' ra' hN hN
  obtain ⟨-, h2⟩ := comparison_of_expressions_under_norm_bounds F one_pos b a m (fun _ : Unit => one_point_to_sign_map N' M q δ)
    (fun _ : Unit => one_point_to_sign_map N' M q δ) 1 hR bool_flag_fin4 valuation_subalgebra_aeval hP hP
  rw [matrix_form_unit_reduction, bilinear_form_trivial_expectation F zero_le_one, mul_one,
    ex_scaling_under_injective_embedding_delta_kernel_encoding_3 F (injective_map_preserves_injectivity_delta_kernel_encoding hφ)] at h1
  have h3 := flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_ex_le F (matrix_form_congr (s := 1) (fun k : κ × Unit => hb k.1)
    (fun i : ι × Unit => ha i.1) (Matrix.kroneckerMap (· * ·) m 1)) one_pos
  refine (h1.trans (mul_le_mul_of_nonneg_left (h3.trans (h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 F 1 _)) (Real.exp_pos _).le)))
    (Real.exp_pos _).le)).trans_eq ?_
  simp [Real.exp_add]
  ring

def corner_distance_structure (R : ℝ) (e' e : weighted_family A) : Prop := ∃ f, e'.is_bounded_refinement R f ∧ f.is_fiber_refinement e

theorem corner_distance_structure.up {R : ℝ} {e' e : weighted_family A} (h : corner_distance_structure R e' e) (c : ℝ) :
    corner_distance_structure R (e'.up c) (e.up c) :=
  let ⟨f, h₁, h₂⟩ := h
  ⟨f.up c, h₁.up c, h₂.up c⟩

theorem corner_distance_structure.mul {R : ℝ} {e' e : weighted_family A} {f' f : weighted_family B} (h : corner_distance_structure R e' e) (h' : corner_distance_structure R f' f) :
    corner_distance_structure R (e'.mul f') (e.mul f) :=
  let ⟨g, h₁, h₂⟩ := h
  let ⟨g', h₁', h₂'⟩ := h'
  ⟨g.mul g', h₁.mul h₁', h₂.mul h₂'⟩

def bounded_approximate_embedding (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → euclidean_plane) (δ R : ℝ) (e' : weighted_family B)
    (e : weighted_family A) : Prop :=
  ∃ f' f, e'.structure_dominance_transitive_closure f' ∧ pushforward_compatibility_delta_kernel_encoding φ M q δ f' f ∧ corner_distance_structure R f e ∧ f'.max_distance ≤ R ∧ f.max_distance ≤ R

theorem matrix_extremal_bound_via_bounded_embedding (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N']
    [Nonempty M] {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → euclidean_plane} {δ R : ℝ}
    (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) {b' : κ → weighted_family B} {a' : ι → weighted_family B} {b : κ → weighted_family A}
    {a : ι → weighted_family A} (hb : ∀ k, bounded_approximate_embedding φ M q δ R (b' k) (b k))
    (ha : ∀ i, bounded_approximate_embedding φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤
      D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (onepoint_action 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) *
        (onepoint_action 1 b a m).ex F 1 := by
  choose h_eq_9 fb hb1 hb2 h_growth_bound_13 h_vanishing_lift w_lower_bound using hb
  choose fa' fa imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer analytic_equiv_property_implication ha4 h_entropy_bound_11 using ha
  choose gb h_last_component_35 growth_bound_2 using h_growth_bound_13
  choose ga a6_coefficient_formula a_le_seven using analytic_equiv_property_implication
  have e1 := flat_instance_indexed_norm_entropy_fiber.structure_dominance_transitive_closure.dominates_ex_le F (matrix_form_congr (s := 1) hb1 imaginary_part_inequality m) one_pos
  have e2 := matrix_extremal_value_bound F hφ hR hq hb2 main_implication_one_holds_number_theoretic_transfer h_vanishing_lift ha4 w_lower_bound h_entropy_bound_11 m
  have eval_rename_sum_inr_eq_aeval_map := matrix_entropy_approximation_bound F (s := 1) one_pos hR h_last_component_35 a6_coefficient_formula m
  have bounded_rational_projection_from_linear_map := matrix_entropy_monotone_indexed_norm_entropy_fiber_3 F (s := 1) one_pos growth_bound_2 a_le_seven m
  refine (e1.trans (e2.trans (mul_le_mul_of_nonneg_right (eval_rename_sum_inr_eq_aeval_map.trans
    (mul_le_mul_of_nonneg_right bounded_rational_projection_from_linear_map (Real.exp_pos _).le)) (Real.exp_pos _).le))).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_3 F 1 _)).trans_eq
    (mul_comm _ _)
  linarith [mul_le_mul_of_nonneg_left hμ (mul_nonneg Real.two_pi_pos.le hR)]

omit [Fintype A] [Fintype B] in
theorem injective_factorization_from_lower_fiber_bound {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧
      ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  classical
  choose g hg using fun x => Function.Embedding.exists_of_card_le_finset (α := Fin lo) (s := S x)
    (by simpa using h x)
  choose ω hω using fun x i => (hS x (g x i)).1 (hg x ⟨i, rfl⟩)
  refine ⟨fun β => (ω β.1 β.2, g β.1 β.2), ?_, fun β => hω β.1 β.2⟩
  rintro ⟨x, i⟩ ⟨x', i'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : x = x' := by rw [← hω x i, ← hω x' i', h₁, h₂]
  exact Prod.ext rfl ((g x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem injective_factorization_from_upper_fiber_bound {m hi : ℕ} (τ : Fin m → A → B)
    (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x)
    (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧
      ∀ β, (φ β).1 = τ β.2 β.1 := by
  classical
  have em : ∀ x, {c // c ∈ S x} ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa using h x)).some
  refine ⟨fun β => (τ β.2 β.1, em (τ β.2 β.1) ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_,
    fun _ => rfl⟩
  have key : ∀ x y (_ : x = y) (u : {c // c ∈ S x}) (v : {c // c ∈ S y}), em x u = em y v →
      (u : Fin m) = v := by
    rintro x _ rfl u v huv
    exact congrArg Subtype.val ((em x).injective huv)
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ hβ
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hβ
  obtain rfl : c = c' := key _ _ h₁ _ _ h₂
  exact Prod.ext (hτ c h₁) rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.delta_kernel_encoding
