import Proofs.ultrametric_valuation_bounds
import Proofs.derivation_extension
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

def option_eval_selector {C A : Type} [Inv A] (ζ : A) (u p q : C → A) : Option (Fin 4 × C) → A :=
  fun o => o.elim ζ fun i => ![u, fun c => (u c)⁻¹, p, q] i.1 i.2
theorem option_eval_selector_preserves_property {C A : Type} [Inv A] {ζ : A} {u p q : C → A} (P : A → Prop) (a : P ζ) (b : ∀ c, P (u c) ∧ P (u c)⁻¹)
    (c : ∀ c, P (p c)) (d : ∀ c, P (q c)) (i) : P (option_eval_selector ζ u p q i) := by
  rcases i with _ | ⟨i, e⟩
  · exact a
  · fin_cases i
    exacts [(b e).1, (b e).2, c e, d e]
theorem option_eval_selector_naturality {C A B : Type} [Inv A] [Inv B] (f : A → B) (h : ∀ x, f x⁻¹ = (f x)⁻¹) (ζ : A) (u p q : C → A) :
    (fun i => f (option_eval_selector ζ u p q i)) = option_eval_selector (f ζ) (fun c => f (u c)) (fun c => f (p c)) fun c => f (q c) := by
  funext i
  rcases i with _ | ⟨i, e⟩
  · rfl
  · fin_cases i
    exacts [rfl, h _, rfl, rfl]

theorem multiplicative_submultiplicative.one' {k ν C : Type} [Field k] [Fintype C] [Nonempty C] {v : AbsoluteValue k ℝ} {ρ : ℕ} {row : ν → Fin ρ → k}
    {wt : ν → ℝ} {Q : Set ν} {b : ℝ} {r : Fin ρ → k} (h0 : 0 ≤ b) (h : ∃ j, j ∈ Q ∧ r = row j ∧ wt j ≤ b) :
    multiplicative_submultiplicative v row wt Q C b r := by
  obtain ⟨j, a, rfl, c⟩ := h
  exact multiplicative_submultiplicative.one_2 (Classical.arbitrary C) a c h0

structure quaternion_structure (S : number_field_growth_data) (O C X : Type) where
  k₀ : Subfield S.G
  x : O → C → is_real_vector S
  l : X → is_real_vector S
  e : X → O → ℤ
  c₀ : O → C
  ζ : is_real_vector S
  u : C → is_real_vector S
  A : O → C → C → is_real_vector S
  W : C → MvPolynomial (Option (Fin 4 × C)) ℚ
  option_condition : ℕ → ValuationSubring ℂ → Prop
  w : ℕ → ℝ
  Rel : ∀ m, O → (C → S.k m) → (C → C → S.k m) → Prop
namespace quaternion_structure
variable {S : number_field_growth_data} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] (D : quaternion_structure S O C X)
abbrev is_derivation_subring_filter_adjoin := Derivation D.k₀ S.G S.G
def gen : (O × C) ⊕ X → S.G := Sum.elim (fun p => germ_eval_ring_hom S (D.x p.1 p.2)) fun χ => germ_eval_ring_hom S (D.l χ)
def K : IntermediateField D.k₀ S.G := IntermediateField.adjoin D.k₀ (Set.range D.gen)
def cluster_set_def (χ : X) (c : O → C) : is_real_vector S := D.l χ * ∏ o, D.x o (c o) ^ D.e χ o
def saturation_set (δ : D.is_derivation_subring_filter_adjoin) (o : O) (b : C) : S.G := ∑ c, germ_eval_ring_hom S (D.A o b c) * δ (germ_eval_ring_hom S (D.x o c))
def block_submodule_construction (δ : D.is_derivation_subring_filter_adjoin) (o : O) (c : C) : S.G :=
  aeval (option_eval_selector (germ_eval_ring_hom S D.ζ) (fun e => germ_eval_ring_hom S (D.u e)) (D.saturation_set δ o) fun c' => germ_eval_ring_hom S (D.x o c' / D.x o c)) (D.W c)
def evaluate_group_homomorphism_at_point (δ : D.is_derivation_subring_filter_adjoin) (a : is_real_vector S) : S.G := (germ_eval_ring_hom S a)⁻¹ * δ (germ_eval_ring_hom S a)
def commutation_with (δ : D.is_derivation_subring_filter_adjoin) (χ : X) : S.G := δ (D.evaluate_group_homomorphism_at_point δ (D.l χ)) - ∑ o, D.e χ o * D.block_submodule_construction δ o (D.c₀ o)
structure base_change_data : Prop where
  o : ↑D.k₀ = S.o
  alg : ∀ x, IsAlgebraic D.k₀ (germ_eval_ring_hom S x) → germ_eval_ring_hom S x ∈ D.k₀
  tower_one_lower_bound : ∀ a ∈ D.K, a ∈ S.main_hypotheses_bundle_automorphic_transfer_framework_2
  pos : ∃ j, D.gen j ∉ D.k₀
  one : ∀ o, D.x o (D.c₀ o) = 1
  nz : ∀ o c m m', D.x o c m ≠ 0 → D.x o c m' ≠ 0
  bounded_witness_exists : ∀ χ m, D.l χ m ≠ 0
  ring_hom_agreement_on_vanishing_elements : germ_eval_ring_hom S D.ζ ∈ D.k₀ ∧ ∀ c, germ_eval_ring_hom S (D.u c) ∈ D.k₀
  wt : (∀ m, @p_adic_condition (S.k m) (S.product_sum_eval m) (D.option_condition m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0)
  delta_x_expansion_sum : ∃ 𝒟 : O → C → C → S.G, (∀ o c b, 𝒟 o c b ∈ D.K) ∧ ∀ (δ : D.is_derivation_subring_filter_adjoin) o c, δ (germ_eval_ring_hom S (D.x o c)) = ∑ b, 𝒟 o c b * D.saturation_set δ o b
  delta_eq_difference : ∀ δ : D.is_derivation_subring_filter_adjoin, (∀ o b, δ (D.saturation_set δ o b) = 0) → ∀ o c, D.x o c 0 ≠ 0 →
    δ (D.evaluate_group_homomorphism_at_point δ (D.x o c)) = D.block_submodule_construction δ o c - D.block_submodule_construction δ o (D.c₀ o)
  product_finite_type_cond : ∀ (δ : D.is_derivation_subring_filter_adjoin) o (ω : C → is_real_vector S) (d : C → C → is_real_vector S), (∀ b, germ_eval_ring_hom S (ω b) = D.saturation_set δ o b) →
    (∀ c c', germ_eval_ring_hom S (d c c') = δ (germ_eval_ring_hom S (D.x o c' / D.x o c))) → ∀ᶠ m in (S.𝒰 : Filter ℕ), D.Rel m o (ω · m) fun c c' => d c c' m
  encoding_bound : ∃ n : ℕ, ∀ m (v : AbsoluteValue (S.k m) ℝ) E o c, ultrametric_bounded_ultrametric_germ_davenport v E → v 2⁻¹ ≤ E → (∀ e, v (D.u e m) ≤ E ∧ v (D.u e m)⁻¹ ≤ E) →
    D.x o c m ≠ 0 → (∀ c', v (D.x o c' m / D.x o c m) ≤ 1) → ∃ A : C → C → S.k m, (∀ b c', v (A b c') ≤ E ^ n) ∧
      ∀ ω d, D.Rel m o ω d → ∀ b, ω b = ∑ c', A b c' * d c c'
  tor : ∀ m (v : AbsoluteValue (S.k m) ℝ) (c : O → C) χ (V : ValuationSubring ℂ),
    (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → (∀ p : S.k m, (p : ℂ) ∈ V ↔ v p ≤ 1) →
      ¬ D.option_condition m V → v (D.cluster_set_def χ c m) = 1
abbrev structure_admissible_data (O C X Φ : Type) := (O × C × C) ⊕ (X × (O → C)) ⊕ Φ
def height_bind_le {Φ : Type} (φ : Φ → is_real_vector S) : structure_admissible_data O C X Φ → is_real_vector S :=
  Sum.elim (fun p => D.x p.1 p.2.2 / D.x p.1 p.2.1) (Sum.elim (fun p => D.cluster_set_def p.1 p.2) φ)
def local_data_structure_p_adic_valuation_galois_2 {Φ k : Type} [Field k] {ρ : ℕ} (v : AbsoluteValue k ℝ) (ω : Fin ρ → O → C → k) (ξ : structure_admissible_data O C X Φ → k)
    (d : Fin ρ → structure_admissible_data O C X Φ → k) (c : O → C) (r : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧
  ((∃ o e, r = fun i => ω i o e) ∨ (∃ χ, r = fun i => (ξ (.inr (.inl (χ, c))))⁻¹ * d i (.inr (.inl (χ, c)))) ∨
    ∃ f, r = (fun i => d i (.inr (.inr f))) ∧ max 1 (v (ξ (.inr (.inr f)))) ^ 2 ≤ b)
variable {D}
omit [Fintype O] [Fintype C] [Fintype X] in
theorem derivation_vanishes_on_k0 (δ : D.is_derivation_subring_filter_adjoin) {a : S.G} (h : a ∈ D.k₀) : δ a = 0 := δ.map_algebraMap ⟨a, h⟩
omit [Fintype O] [Fintype C] [Fintype X] in
theorem dft_sum (δ : D.is_derivation_subring_filter_adjoin) (e : ℤ) (a : S.G) : δ (e * a) = e * δ a := by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
omit [Fintype O] [Fintype C] [Fintype X] in
theorem ratio_in_multiplicative_set (q : ℚ) : algebraMap ℚ S.G q ∈ D.k₀ := by
  rw [eq_ratCast]
  exact SubfieldClass.ratCast_mem _ q

theorem frobenius_element_product_formula (χ : X) (c : O → C) : germ_eval_ring_hom S (D.cluster_set_def χ c) = germ_eval_ring_hom S (D.l χ) * ∏ o, germ_eval_ring_hom S (D.x o (c o)) ^ D.e χ o := by
  simp only [cluster_set_def, map_mul, map_prod, germ_zpow]
theorem generator_in_K (j) : D.gen j ∈ D.K := IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
theorem test_function_values_in_K {Φ : Type} {φ : Φ → is_real_vector S} (h : ∀ f, germ_eval_ring_hom S (φ f) ∈ D.K) (j) : germ_eval_ring_hom S (D.height_bind_le φ j) ∈ D.K := by
  rcases j with ⟨o, c, c'⟩ | ⟨χ, c⟩ | f
  · exact (germ_div _ _).symm ▸ div_mem (generator_in_K (.inl (o, c'))) (generator_in_K (.inl (o, c)))
  · exact (frobenius_element_product_formula χ c).symm ▸ mul_mem (generator_in_K (.inr χ)) (prod_mem fun o _ => zpow_mem (generator_in_K (.inl (o, c o))) _)
  · exact h f
theorem base_change_data.frobenius_at_c0_is_l (hD : D.base_change_data) (χ : X) : D.cluster_set_def χ D.c₀ = D.l χ := by simp [cluster_set_def, hD.one]
theorem base_change_data.rep (hD : D.base_change_data) {a : S.G} (h : a ∈ D.K) : ∃ z, germ_eval_ring_hom S z = a :=
  let ⟨z, _, e, _⟩ := hD.tower_one_lower_bound a h
  ⟨z, e.symm⟩
theorem base_change_data.derivative_frobenius_expansion (hD : D.base_change_data) (δ : D.is_derivation_subring_filter_adjoin) (χ : X) {c : O → C} (hc : ∀ o, D.x o (c o) 0 ≠ 0) :
    D.evaluate_group_homomorphism_at_point δ (D.cluster_set_def χ c) = D.evaluate_group_homomorphism_at_point δ (D.l χ) + ∑ o, D.e χ o * D.evaluate_group_homomorphism_at_point δ (D.x o (c o)) := by
  simp only [evaluate_group_homomorphism_at_point, frobenius_element_product_formula]
  exact log_derivatives δ _ _ _ (fun o => germ_ne_zero_iff_eventually_ne_zero.2 (.of_forall fun m => hD.nz _ _ _ _ (hc o))) (germ_ne_zero_iff_eventually_ne_zero.2 (.of_forall (hD.bounded_witness_exists χ)))
theorem base_change_data.finite_transversal (hD : D.base_change_data) {ρ : ℕ} (δ : Fin ρ → D.is_derivation_subring_filter_adjoin) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Φ : Type} {φ : Φ → is_real_vector S}
    (h : ∀ f, germ_eval_ring_hom S (φ f) ∈ D.K) : ∃ (d : Fin ρ → structure_admissible_data O C X Φ → is_real_vector S) (ω : Fin ρ → O → C → is_real_vector S),
      (∀ i j, germ_eval_ring_hom S (d i j) = δ i (germ_eval_ring_hom S (D.height_bind_le φ j))) ∧ ∀ i o b, germ_eval_ring_hom S (ω i o b) = D.saturation_set (δ i) o b := by
  choose d hd using fun i j => hD.rep (hK i _ (test_function_values_in_K h j))
  choose z hz using fun i (p : O × C) => hD.rep (hK i _ (generator_in_K (.inl p)))
  exact ⟨d, fun i o b => ∑ c, D.A o b c * z i (o, c), hd, fun i o b => by
    simp only [map_sum, map_mul, hz]; rfl⟩

theorem base_change_data.use (hD : D.base_change_data) [Nonempty C] (h0 : quotient_ker_one_minus_sigma_mod_range) (intro_hypothesis_12 : schanuel_type_inequality_height_bounds_and_theta_series_approximation) {ρ : ℕ} (pred_trace : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.is_derivation_subring_filter_adjoin) {Φ τ : Type} [Fintype Φ] [Fintype τ] {φ : Φ → is_real_vector S} (hφ : ∀ f, germ_eval_ring_hom S (φ f) ∈ D.K)
    {d : Fin ρ → structure_admissible_data O C X Φ → is_real_vector S} {ω : Fin ρ → O → C → is_real_vector S} (hd : ∀ i j, germ_eval_ring_hom S (d i j) = δ i (germ_eval_ring_hom S (D.height_bind_le φ j)))
    (hω : ∀ i o b, germ_eval_ring_hom S (ω i o b) = D.saturation_set (δ i) o b) (t : τ → is_real_vector S) (ht : ∀ x, germ_eval_ring_hom S (t x) ∈ D.k₀) (a n : ℕ) (ha : 0 < a)
    (y y' : is_real_vector S) (h : ∀ᶠ m in (S.𝒰 : Filter ℕ), y' m ≠ 0 ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (c : O → C) (E P : ℝ),
      (∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1) → ultrametric_bounded_ultrametric_germ_davenport v E → (∀ x, v (t x m) ≤ E) →
      (∀ (r : Fin ρ → Fin ρ → S.k m) (b : Fin ρ → ℝ), (∀ j, local_data_structure_p_adic_valuation_galois_2 v (fun i o e => ω i o e m) (D.height_bind_le φ · m) (fun i j => d i j m) c (r j) (b j)) →
        v (Matrix.of r).det ≤ P * ∏ j, b j) → v (y m) ≤ E ^ n * P ^ a ∧ v (y' m) ≤ E ^ n * P ^ a) :
    germ_eval_ring_hom S y / germ_eval_ring_hom S y' ∈ D.k₀ := by
  classical
  obtain ⟨n₀, h2⟩ := hD.encoding_bound
  have eK : IntermediateField.adjoin D.k₀ (Set.range fun j => germ_eval_ring_hom S (D.height_bind_le φ j)) = D.K :=
    le_antisymm (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact test_function_values_in_K hφ j))
      (IntermediateField.adjoin.mono _ _ _ (by
        rintro _ ⟨⟨o, c⟩ | χ, rfl⟩
        · exact ⟨.inl (o, D.c₀ o, c), congrArg (germ_eval_ring_hom S) ((congrArg (D.x o c / ·) (hD.one o)).trans (div_one _))⟩
        · exact ⟨.inr (.inl (χ, D.c₀)), congrArg (germ_eval_ring_hom S) (hD.frobenius_at_c0_is_l χ)⟩))
  refine algebraic_independence_main h0 intro_hypothesis_12 D.k₀ hD.o a (n + (Fintype.card (Fin ρ → C) + n₀ * ρ) * a) ha (D.height_bind_le φ) δ d
    (Sum.elim (fun _ => false) (Sum.elim (fun _ => true) fun _ => false)) D.option_condition D.w (fun j => hD.tower_one_lower_bound _ (test_function_values_in_K hφ j))
    (by rw [eK, pred_trace]) (fun i j => (hd i j).symm) hD.wt.1 hD.wt.2 (Sum.elim t (option_eval_selector 2⁻¹ D.u D.u D.u)) (by
      rintro (x | x)
      · exact ht x
      · exact option_eval_selector_preserves_property (fun z => germ_eval_ring_hom S z ∈ D.k₀) (by rw [germ_inv, map_ofNat]; exact inv_mem (ofNat_mem _ 2))
          (fun c => ⟨hD.ring_hom_agreement_on_vanishing_elements.2 c, inv_mem (hD.ring_hom_agreement_on_vanishing_elements.2 c)⟩) hD.ring_hom_agreement_on_vanishing_elements.2 hD.ring_hom_agreement_on_vanishing_elements.2 x) y y' ?_
  have h1 := eventually_all.2 fun i => eventually_all.2 fun o =>
    hD.product_finite_type_cond (δ i) o (ω i o) (fun c c' => d i (.inl (o, c, c'))) (hω i o) fun c c' => hd i _
  filter_upwards [h, h1] with m h h1
  clear eK hd hω ht pred_trace
  refine ⟨h.1, fun v => ?_⟩
  choose c hc using fun o => Finite.exists_max fun c => v (D.x o c m)
  have hb : ∀ o, D.x o (c o) m ≠ 0 ∧ ∀ c', v (D.x o c' m / D.x o (c o) m) ≤ 1 := fun o => by
    have a1 : v 1 ≤ v (D.x o (c o) m) := (congrArg v (congrFun (hD.one o) m)).ge.trans (hc o _)
    rw [map_one] at a1
    exact ⟨v.pos_iff.1 (by linarith), fun c' => by rw [map_div₀]; exact div_le_one_of_le₀ (hc o c') (v.nonneg _)⟩
  refine ⟨{j | Sum.elim (fun p => p.2.1 = c p.1) (Sum.elim (fun p => p.2 = c) fun _ => True) j}, ?_,
    fun E R hE ht hR hM => ?_⟩
  · rintro (p | ⟨χ, c'⟩ | f) hj e
    · exact absurd e Bool.false_ne_true
    · obtain rfl : c' = c := hj
      refine ⟨?_, fun V => hD.tor m v _ χ V hb⟩
      change D.l χ m * (∏ o, D.x o (c' o) ^ D.e χ o) m ≠ 0
      rw [Finset.prod_apply]
      exact mul_ne_zero (hD.bounded_witness_exists χ m) (Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (hb o).1)
    · exact absurd e Bool.false_ne_true
  have mu_prime_at_base : 1 ≤ E ^ n₀ := one_le_pow₀ hE.1
  have := h.2 v c E (E ^ (Fintype.card (Fin ρ → C) + n₀ * ρ) * R) hb hE (fun x => ht (.inl x)) fun r b hr => by
    have bound_iterated : ∀ j, b j ≤ E ^ n₀ * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) mu_prime_at_base
    have index_three : ∀ j, 0 ≤ E ^ n₀ * b j := fun j => (zero_le_one.trans (hr j).1).trans (bound_iterated j)
    refine (det_valuation_product_bound (C := C) hE hR (fun j => (conditional_weight_pos _ _ _ _).le) hM index_three fun j => ?_).trans (le_of_eq ?_)
    · obtain ⟨a1, ⟨o, e, a2⟩ | ⟨χ, a2⟩ | ⟨f, a2, a3⟩⟩ := hr j
      · obtain ⟨A, a3, a_le_t_minus_invR_times_J_with_Q⟩ := h2 m v E o (c o) hE (ht (.inr none))
          (fun e => ⟨ht (.inr (some (0, e))), ht (.inr (some (1, e)))⟩) (hb o).1 (hb o).2
        refine ⟨A e, fun c' => .inl (o, c o, c'), a2.trans (funext fun i => (a_le_t_minus_invR_times_J_with_Q _ _ (h1 i o) e).trans ?_),
          fun c' => ⟨rfl, mul_le_mul (a3 e c') (le_trans ?_ a1) (conditional_weight_pos _ _ _ _).le (zero_le_one.trans mu_prime_at_base)⟩⟩
        · rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) ((congrArg (· * _) inv_one).trans (one_mul _)).symm
        · exact le_of_eq ((congrArg (· ^ 2) (max_eq_left ((hb o).2 c'))).trans (one_pow 2))
      · exact multiplicative_submultiplicative.one' (index_three j) ⟨Sum.inr (Sum.inl (χ, c)), rfl, a2, a1.trans (bound_iterated j)⟩
      · exact multiplicative_submultiplicative.one' (index_three j) ⟨Sum.inr (Sum.inr f), trivial,
          a2.trans (funext fun i => ((congrArg (· * _) inv_one).trans (one_mul _)).symm), a3.trans (bound_iterated j)⟩
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      ring
  rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
end quaternion_structure

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
