import Proofs.transcendence_conditions
import Proofs.definable_vanishing_property
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace transcendence_main_conjectures.derivation_vanishing_independence
open MvPolynomial arithmetical_definability.construction_data_bounded_families_cusp_forms derivation_frame_existence.primcodable_structure.parametric_vanishing_property

section feasible_set_def
variable {ι κ ν : Type} [Fintype κ] (P : MvPolynomial ι ℂ) (A : κ → MvPolynomial ι ℂ) (Q : Option ι → MvPolynomial κ ℂ)
  (F : κ × ν → MvPolynomial κ ℂ)
def image_submodule_under_C (z : ι → ℂ) (c : κ) (q : κ → ℂ) : Prop := eval z P = 0 ∧ eval z (A c) ≠ 0 ∧ ∀ i, eval z (A c) * q i = eval z (A i)
def good_pair_condition_algebraic_independence_heights_3 (o : κ) : Prop := ∃ z q, image_submodule_under_C P A z o q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q none) ≠ 0
def galois_root_adjoin (o : κ) : Prop := ∀ z q, image_submodule_under_C P A z o q → ∀ i, eval q (Q (some i)) = z i * eval q (Q none)
def sl2_triple_quadratic_forms (c : κ) (q : κ → ℂ) : Prop := ∀ l, eval q (F (c, l)) = 0
def hilbert_irreducibility_degree3 : Prop := ∀ z c q, image_submodule_under_C P A z c q → sl2_triple_quadratic_forms F c q
def domain_equiv_transfer (c : κ) (q w : κ → ℂ) : Prop := ∀ l, ∑ i, w i * eval q (pderiv i (F (c, l))) = 0
def character_type (n : ℕ) (c : κ) (q : κ → ℂ) : Prop := ∃ J : Fin n → κ, ∀ w : κ → ℂ, domain_equiv_transfer F c q w → (∀ j, w (J j) = 0) → w = 0
def asymptotic_height_bound (n : ℕ) : Prop := ∀ c q, sl2_triple_quadratic_forms F c q → character_type F n c q
def slice_height_bound (ν : Type) (b n : ℕ) (o : κ) : Prop := (∃ Q : Option ι → MvPolynomial κ ℂ, (∀ j, (Q j).totalDegree ≤ b) ∧ good_pair_condition_algebraic_independence_heights_3 P A Q o ∧ galois_root_adjoin P A Q o) ∧
  ∃ F : κ × ν → MvPolynomial κ ℂ, (∀ j, (F j).totalDegree ≤ b) ∧ hilbert_irreducibility_degree3 P A F ∧ asymptotic_height_bound F n
def existence_of_A_with_combined_property (ν : Type) (b n : ℕ) (o : κ) : Prop := ∃ A : κ → MvPolynomial ι ℂ, (∀ j, (A j).totalDegree ≤ b) ∧ slice_height_bound P A ν b n o
end feasible_set_def

theorem residue_map_eq_zero_iff_not_unit (b n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ) : (∃ M ≤ b, existence_of_A_with_combined_property P (Fin b) b n (0 : Fin (M + 1))) ↔ lattice_structure b P :=
  exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, ⟨Q, h2, r1, r2⟩, F, h3, real_inequality_convexity, zmod4_eval_ring_hom⟩ => ⟨Q, fun c l => F (c, l), h1, h2, fun c l => h3 (c, l), r1, r2, real_inequality_convexity,
      fun c q h => (zmod4_eval_ring_hom c q h).imp fun _ g w u v => g w u (congrFun v)⟩,
    fun ⟨Q, F, h1, h2, h3, r1, r2, real_inequality_convexity, zmod4_eval_ring_hom⟩ => ⟨h1, ⟨Q, h2, r1, r2⟩, fun p => F p.1 p.2, fun p => h3 p.1 p.2, real_inequality_convexity,
      fun c q h => (zmod4_eval_ring_hom c q h).imp fun _ g w u v => g w u (_root_.funext v)⟩⟩

def approximation_transfer_3 (Γ : low_rank_decomposition_circuit_complexity_encoding_3) {ι κ : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] (A : ∀ a, κ a → MvPolynomial (ι a) ℂ) : Prop :=
  transcendence_period_bounds (Γ.index_reindexing_map κ) (ι := fun z => ι z.1) fun z => A z.1 z.2

variable {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {ι κ ν : Γ.α → Type} [∀ a, has_injective_code (ι a)] [∀ a, has_injective_code (κ a)] [∀ a, has_injective_code (ν a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)]
  [∀ a, Fintype (ν a)] {b n : Γ.α → ℕ} {P : ∀ a, MvPolynomial (ι a) ℂ} {A : ∀ a, κ a → MvPolynomial (ι a) ℂ}
  {Q : ∀ a, Option (ι a) → MvPolynomial (κ a) ℂ} {F : ∀ a, κ a × ν a → MvPolynomial (κ a) ℂ} {z : ∀ a, ι a → ℂ} {c : ∀ a, κ a}
  {q w : ∀ a, κ a → ℂ} (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure)
include K
theorem pointwise_family_preserved_under_map {Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} (μ : homogeneous_injective_system Γ Δ σ) (h : approximation_transfer_3 Γ A) {j : ∀ x, κ (σ x)} (hj : flatness_data Δ j) :
    transcendence_period_bounds Δ fun x => A (σ x) (j x) := by
  have m := index_reindexing_map K μ hj
  unfold approximation_transfer_3 at h
  have a := mv_polynomial_family_pullback_morphism K m h
  exact a
theorem family_compose_substitution {Δ : low_rank_decomposition_circuit_complexity_encoding_3} {σ : Δ.α → Γ.α} (μ : homogeneous_injective_system Γ Δ σ) (h : approximation_transfer_3 Γ A) : approximation_transfer_3 Δ fun x => A (σ x) := by
  have m := morphism_composition_predicate_morphism_family_closure K μ (sigma_fst_is_nat_fn K (Γ := Δ) (ι := fun x => κ (σ x)))
  have d := projection_preserves_finite K (Γ := Δ) (ι := fun x => κ (σ x))
  have a := pointwise_family_preserved_under_map K m h d
  exact a
theorem pointwise_family_evaluation (h : approximation_transfer_3 Γ A) (hc : flatness_data Γ c) : transcendence_period_bounds Γ fun a => A a (c a) := pointwise_family_preserved_under_map K (identity_is_finite_morphism K) h hc
theorem bounded_degree_existence_lift (t : adic_completion_fundamentals Γ ι) (t' : adic_completion_fundamentals Γ κ) (hb : prime_ideal_with_homogeneous_conditions Γ b) {Φ : ∀ a, (κ a → MvPolynomial (ι a) ℂ) → Prop}
    (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ A : ∀ x, κ (σ x) → MvPolynomial (ι (σ x)) ℂ, approximation_transfer_3 Δ A → formula_in_context Δ fun x => Φ (σ x) (A x)) :
    formula_in_context Γ fun a => ∃ A : κ a → MvPolynomial (ι a) ℂ, (∀ j, (A j).totalDegree ≤ b a) ∧ Φ a A := by
  have y := pi_fin_is_finite_family K (option_preserves_finite_family K t) hb
  have e := ((K.map_aeval_2 Γ ι t).1 b hb).1
  refine pred_iff_subst (bilinear_existence_transfer K y t' (Φ := fun a x => Φ a fun j => mv_poly_from_option_function (x j)) fun Δ σ μ x hx => ?_) fun a =>
    ⟨fun ⟨x, g⟩ => ⟨_, fun j => (e a _).2 ⟨x j, rfl⟩, g⟩, fun ⟨A, g, g'⟩ => ?_⟩
  · refine h Δ σ μ (fun u j => mv_poly_from_option_function (x u j)) ?_
    have m := sigma_fst_is_nat_fn K (Γ := Δ) (ι := fun u => κ (σ u))
    have M := morphism_composition_predicate_morphism_family_closure K μ m
    have d := projection_preserves_finite K (Γ := Δ) (ι := fun u => κ (σ u))
    have x₁ := analytic_substitution K m hx
    have r := analytic_eval_definable K x₁ d
    have t₁ := index_family_pullback_morphism K M t
    have b₁ := natural_transform_pullback_morphism K M hb
    have a := definable_complex_symmetric_function K t₁ b₁ r
    exact a
  · choose x hx using fun j => (e a (A j)).1 (g j)
    exact ⟨x, (_root_.funext hx : A = _) ▸ g'⟩

theorem relation_holds_pointwise (t : adic_completion_fundamentals Γ ι) (t' : adic_completion_fundamentals Γ κ) (hP : transcendence_period_bounds Γ P) (hA : approximation_transfer_3 Γ A) (hz : vec_2 Γ z) (hc : flatness_data Γ c) (hq : vec_2 Γ q) :
    formula_in_context Γ fun a => image_submodule_under_C (P a) (A a) (z a) (c a) (q a) := by
  have a1 := poly_size_bound K (definable_eval_complex K t hP hz)
  have e := definable_eval_complex K t (pointwise_family_evaluation K hA hc) hz
  have a2 := not_of_pred K (poly_size_bound K e)
  have a3 := decidable_forall_sigma K t' (Φ := fun a i => eval (z a) (A a (c a)) * q a i = eval (z a) (A a i)) fun Δ σ μ i hi => by
    have e₁ := function_pullback_morphism K μ e
    have q₁ := compose_finite_morphism_finite_family K μ hq hi
    have p := pointwise_family_preserved_under_map K μ hA hi
    have t₁ := index_family_pullback_morphism K μ t
    have z₁ := element_family_pullback_morphism K μ hz
    have a := bool_eq_definable K (bool_mul_definable K e₁ q₁) (definable_eval_complex K t₁ p z₁)
    exact a
  have a := and_of_pred K a1 (and_of_pred K a2 a3)
  exact a
theorem condition_holds_pointwise_derivation_vanishing_independence_2 (t : adic_completion_fundamentals Γ ι) (t' : adic_completion_fundamentals Γ κ) (hP : transcendence_period_bounds Γ P) (hA : approximation_transfer_3 Γ A) (hQ : approximation_transfer_3 Γ Q) (hc : flatness_data Γ c) :
    formula_in_context Γ fun a => good_pair_condition_algebraic_independence_heights_3 (P a) (A a) (Q a) (c a) := by
  have q0 := pointwise_family_evaluation K hQ (definable_none_option K (Γ := Γ) (ι := ι))
  refine function_existence_transfer K t (Φ := fun a z => ∃ q, image_submodule_under_C (P a) (A a) z (c a) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q a none) ≠ 0) fun Δ σ μ z hz => ?_
  have y := index_family_pullback_morphism K μ t'
  refine function_existence_transfer K y (Φ := fun u q => image_submodule_under_C (P (σ u)) (A (σ u)) (z u) (c (σ u)) q ∧ (∀ i, q i ≠ 0) ∧ eval q (Q (σ u) none) ≠ 0)
    fun Θ θ μ' q hq => ?_
  have M := morphism_composition_predicate_morphism_family_closure K μ μ'
  have t₁ := index_family_pullback_morphism K M t
  have t₂ := index_family_pullback_morphism K M t'
  have P₁ := mv_polynomial_family_pullback_morphism K M hP
  have A₁ := family_compose_substitution K M hA
  have z₁ := element_family_pullback_morphism K μ' hz
  have c₁ := reindex_preserves_finite K M hc
  have q₁ := mv_polynomial_family_pullback_morphism K M q0
  have a1 := relation_holds_pointwise K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := decidable_forall_sigma K t₂ (Φ := fun u i => q u i ≠ 0) fun _ _ m i hi => by
    have a := not_of_pred K (poly_size_bound K (compose_finite_morphism_finite_family K m hq hi))
    exact a
  have a3 := not_of_pred K (poly_size_bound K (definable_eval_complex K t₂ q₁ hq))
  have a := and_of_pred K a1 (and_of_pred K a2 a3)
  exact a
theorem condition_holds_pointwise_derivation_vanishing_independence_3 (t : adic_completion_fundamentals Γ ι) (t' : adic_completion_fundamentals Γ κ) (hP : transcendence_period_bounds Γ P) (hA : approximation_transfer_3 Γ A) (hQ : approximation_transfer_3 Γ Q) (hc : flatness_data Γ c) :
    formula_in_context Γ fun a => galois_root_adjoin (P a) (A a) (Q a) (c a) := by
  have q0 := pointwise_family_evaluation K hQ (definable_none_option K (Γ := Γ) (ι := ι))
  refine decidable_forall_pi K t (Φ := fun a z => ∀ q, image_submodule_under_C (P a) (A a) z (c a) q → ∀ i, eval q (Q a (some i)) = z i * eval q (Q a none))
    fun Δ σ μ z hz => ?_
  have y := index_family_pullback_morphism K μ t'
  refine decidable_forall_pi K y (Φ := fun u q => image_submodule_under_C (P (σ u)) (A (σ u)) (z u) (c (σ u)) q →
    ∀ i, eval q (Q (σ u) (some i)) = z u i * eval q (Q (σ u) none)) fun Θ θ μ' q hq => ?_
  have M := morphism_composition_predicate_morphism_family_closure K μ μ'
  have t₁ := index_family_pullback_morphism K M t
  have t₂ := index_family_pullback_morphism K M t'
  have P₁ := mv_polynomial_family_pullback_morphism K M hP
  have A₁ := family_compose_substitution K M hA
  have Q₁ := family_compose_substitution K M hQ
  have z₁ := element_family_pullback_morphism K μ' hz
  have c₁ := reindex_preserves_finite K M hc
  have q₁ := mv_polynomial_family_pullback_morphism K M q0
  have a1 := relation_holds_pointwise K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have e := definable_eval_complex K t₂ q₁ hq
  have a2 := decidable_forall_sigma K t₁ (Φ := fun u i => eval (q u) (Q (σ (θ u)) (some i)) = z (θ u) i * eval (q u) (Q (σ (θ u)) none))
    fun _ _ m i hi => by
    have s := definable_some_option K hi
    have p := pointwise_family_preserved_under_map K m Q₁ s
    have t₃ := index_family_pullback_morphism K m t₂
    have q₂ := element_family_pullback_morphism K m hq
    have e₁ := definable_eval_complex K t₃ p q₂
    have e₂ := compose_finite_morphism_finite_family K m z₁ hi
    have e₃ := function_pullback_morphism K m e
    have a := bool_eq_definable K e₁ (bool_mul_definable K e₂ e₃)
    exact a
  have a := implies_of_pred K a1 a2
  exact a
theorem condition_holds_pointwise_derivation_vanishing_independence_4 (t' : adic_completion_fundamentals Γ κ) (t'' : adic_completion_fundamentals Γ ν) (hF : approximation_transfer_3 Γ F) (hc : flatness_data Γ c) (hq : vec_2 Γ q) : formula_in_context Γ fun a => sl2_triple_quadratic_forms (F a) (c a) (q a) :=
  decidable_forall_sigma K t'' (Φ := fun a l => eval (q a) (F a (c a, l)) = 0) fun Δ σ μ l hl => by
    have c₁ := reindex_preserves_finite K μ hc
    have d := pair_definable_intro K c₁ hl
    have p := pointwise_family_preserved_under_map K μ hF d
    have t₁ := index_family_pullback_morphism K μ t'
    have q₁ := element_family_pullback_morphism K μ hq
    have a := poly_size_bound K (definable_eval_complex K t₁ p q₁)
    exact a
theorem triple_composition_property (t : adic_completion_fundamentals Γ ι) (t' : adic_completion_fundamentals Γ κ) (t'' : adic_completion_fundamentals Γ ν) (hP : transcendence_period_bounds Γ P) (hA : approximation_transfer_3 Γ A) (hF : approximation_transfer_3 Γ F) :
    formula_in_context Γ fun a => hilbert_irreducibility_degree3 (P a) (A a) (F a) := by
  refine decidable_forall_pi K t (Φ := fun a z => ∀ c q, image_submodule_under_C (P a) (A a) z c q → sl2_triple_quadratic_forms (F a) c q) fun Δ₁ σ₁ m₁ z hz => ?_
  have y₁ := index_family_pullback_morphism K m₁ t'
  refine decidable_forall_sigma K y₁ (Φ := fun u c => ∀ q, image_submodule_under_C (P (σ₁ u)) (A (σ₁ u)) (z u) c q → sl2_triple_quadratic_forms (F (σ₁ u)) c q) fun Δ₂ σ₂ m₂ c hc => ?_
  have y₂ := index_family_pullback_morphism K m₂ y₁
  refine decidable_forall_pi K y₂ (Φ := fun u q => image_submodule_under_C (P (σ₁ (σ₂ u))) (A (σ₁ (σ₂ u))) (z (σ₂ u)) (c u) q → sl2_triple_quadratic_forms (F (σ₁ (σ₂ u))) (c u) q)
    fun Δ σ m₃ q hq => ?_
  have M₂ := morphism_composition_predicate_morphism_family_closure K m₂ m₃
  have M := morphism_composition_predicate_morphism_family_closure K m₁ M₂
  have t₁ := index_family_pullback_morphism K M t
  have t₂ := index_family_pullback_morphism K M t'
  have t₃ := index_family_pullback_morphism K M t''
  have P₁ := mv_polynomial_family_pullback_morphism K M hP
  have A₁ := family_compose_substitution K M hA
  have F₁ := family_compose_substitution K M hF
  have z₁ := element_family_pullback_morphism K M₂ hz
  have c₁ := reindex_preserves_finite K m₃ hc
  have a1 := relation_holds_pointwise K t₁ t₂ P₁ A₁ z₁ c₁ hq
  have a2 := condition_holds_pointwise_derivation_vanishing_independence_4 K t₂ t₃ F₁ c₁ hq
  have a := implies_of_pred K a1 a2
  exact a
theorem four_arg_operation_property (t' : adic_completion_fundamentals Γ κ) (t'' : adic_completion_fundamentals Γ ν) (hF : approximation_transfer_3 Γ F) (hc : flatness_data Γ c) (hq : vec_2 Γ q) (hw : vec_2 Γ w) :
    formula_in_context Γ fun a => domain_equiv_transfer (F a) (c a) (q a) (w a) :=
  decidable_forall_sigma K t'' (Φ := fun a l => ∑ i, w a i * eval (q a) (pderiv i (F a (c a, l))) = 0) fun Δ σ μ l hl => by
    have c₁ := reindex_preserves_finite K μ hc
    have d := pair_definable_intro K c₁ hl
    have p := pointwise_family_preserved_under_map K μ hF d
    have t₁ := index_family_pullback_morphism K μ t'
    have s := bounded_sum_transfer K t₁ (Φ := fun u i => w (σ u) i * eval (q (σ u)) (pderiv i (F (σ u) (c (σ u), l u)))) fun Θ θ μ' i hi => by
      have M := morphism_composition_predicate_morphism_family_closure K μ μ'
      have t₂ := index_family_pullback_morphism K M t'
      have p₂ := mv_polynomial_family_pullback_morphism K μ' p
      have p₃ := definable_partial_derivative K t₂ p₂ hi
      have q₂ := element_family_pullback_morphism K M hq
      have e₁ := compose_finite_morphism_finite_family K M hw hi
      have a := bool_mul_definable K e₁ (definable_eval_complex K t₂ p₃ q₂)
      exact a
    have a := poly_size_bound K s
    exact a
theorem four_arg_operation_property_with_n (t' : adic_completion_fundamentals Γ κ) (t'' : adic_completion_fundamentals Γ ν) (hn : prime_ideal_with_homogeneous_conditions Γ n) (hF : approximation_transfer_3 Γ F) (hc : flatness_data Γ c) (hq : vec_2 Γ q) :
    formula_in_context Γ fun a => character_type (F a) (n a) (c a) (q a) := by
  have y := pi_fin_is_finite_family K t' hn
  refine embed_fin_z_into_fin_ten K y (Φ := fun a J => ∀ w : κ a → ℂ, domain_equiv_transfer (F a) (c a) (q a) w → (∀ j, w (J j) = 0) → w = 0) fun Δ σ μ J left_kernel_of_one_minus_eps => ?_
  have y₁ := index_family_pullback_morphism K μ t'
  refine decidable_forall_pi K y₁ (Φ := fun u w => domain_equiv_transfer (F (σ u)) (c (σ u)) (q (σ u)) w → (∀ j, w (J u j) = 0) → w = 0) fun Θ θ μ' w hw => ?_
  have M := morphism_composition_predicate_morphism_family_closure K μ μ'
  have t₂ := index_family_pullback_morphism K M t'
  have t₃ := index_family_pullback_morphism K M t''
  have F₁ := family_compose_substitution K M hF
  have c₁ := reindex_preserves_finite K M hc
  have q₁ := element_family_pullback_morphism K M hq
  have J₁ := reindex_preserves_finite K μ' left_kernel_of_one_minus_eps
  have n₁ := fin_is_finite_family K (natural_transform_pullback_morphism K M hn)
  have a1 := four_arg_operation_property K t₂ t₃ F₁ c₁ q₁ hw
  have a2 := decidable_forall_sigma K n₁ (Φ := fun u j => w u (J (θ u) j) = 0) fun _ _ m j hj => by
    have J₂ := reindex_preserves_finite K m J₁
    have d := definable_apply K J₂ hj
    have a := poly_size_bound K (compose_finite_morphism_finite_family K m hw d)
    exact a
  have a3 := zero_set_ae K t₂ hw
  have a := implies_of_pred K a1 (implies_of_pred K a2 a3)
  exact a
theorem two_arg_operation_property (t' : adic_completion_fundamentals Γ κ) (t'' : adic_completion_fundamentals Γ ν) (hn : prime_ideal_with_homogeneous_conditions Γ n) (hF : approximation_transfer_3 Γ F) : formula_in_context Γ fun a => asymptotic_height_bound (F a) (n a) := by
  refine decidable_forall_sigma K t' (Φ := fun a c => ∀ q, sl2_triple_quadratic_forms (F a) c q → character_type (F a) (n a) c q) fun Δ σ μ c hc => ?_
  have y := index_family_pullback_morphism K μ t'
  refine decidable_forall_pi K y (Φ := fun u q => sl2_triple_quadratic_forms (F (σ u)) (c u) q → character_type (F (σ u)) (n (σ u)) (c u) q) fun Θ θ μ' q hq => ?_
  have M := morphism_composition_predicate_morphism_family_closure K μ μ'
  have t₂ := index_family_pullback_morphism K M t'
  have t₃ := index_family_pullback_morphism K M t''
  have F₁ := family_compose_substitution K M hF
  have c₁ := reindex_preserves_finite K μ' hc
  have n₁ := natural_transform_pullback_morphism K M hn
  have a1 := condition_holds_pointwise_derivation_vanishing_independence_4 K t₂ t₃ F₁ c₁ hq
  have a2 := four_arg_operation_property_with_n K t₂ t₃ n₁ F₁ c₁ hq
  have a := implies_of_pred K a1 a2
  exact a
theorem six_arg_operation_property (t : adic_completion_fundamentals Γ ι) (t' : adic_completion_fundamentals Γ κ) (t'' : adic_completion_fundamentals Γ ν) (hb : prime_ideal_with_homogeneous_conditions Γ b) (hn : prime_ideal_with_homogeneous_conditions Γ n) (hP : transcendence_period_bounds Γ P) (hA : approximation_transfer_3 Γ A) (hc : flatness_data Γ c) :
    formula_in_context Γ fun a => slice_height_bound (P a) (A a) (ν a) (b a) (n a) (c a) := by
  have o := option_preserves_finite_family K t
  have p := product_preserves_finite_family K t' t''
  have a1 := bounded_degree_existence_lift K t' o hb (Φ := fun a Q => good_pair_condition_algebraic_independence_heights_3 (P a) (A a) Q (c a) ∧ galois_root_adjoin (P a) (A a) Q (c a)) fun Δ σ μ Q hQ => by
    have t₁ := index_family_pullback_morphism K μ t
    have t₂ := index_family_pullback_morphism K μ t'
    have P₁ := mv_polynomial_family_pullback_morphism K μ hP
    have A₁ := family_compose_substitution K μ hA
    have c₁ := reindex_preserves_finite K μ hc
    have box_power := condition_holds_pointwise_derivation_vanishing_independence_2 K t₁ t₂ P₁ A₁ hQ c₁
    have box_scalar_multiple := condition_holds_pointwise_derivation_vanishing_independence_3 K t₁ t₂ P₁ A₁ hQ c₁
    have a := and_of_pred K box_power box_scalar_multiple
    exact a
  have a2 := bounded_degree_existence_lift K t' p hb (Φ := fun a F => hilbert_irreducibility_degree3 (P a) (A a) F ∧ asymptotic_height_bound F (n a)) fun Δ σ μ F hF => by
    have t₁ := index_family_pullback_morphism K μ t
    have t₂ := index_family_pullback_morphism K μ t'
    have t₃ := index_family_pullback_morphism K μ t''
    have P₁ := mv_polynomial_family_pullback_morphism K μ hP
    have A₁ := family_compose_substitution K μ hA
    have n₁ := natural_transform_pullback_morphism K μ hn
    have box_power := triple_composition_property K t₁ t₂ t₃ P₁ A₁ hF
    have box_scalar_multiple := two_arg_operation_property K t₂ t₃ n₁ hF
    have a := and_of_pred K box_power box_scalar_multiple
    exact a
  have a := and_of_pred K a1 a2
  exact a
theorem five_arg_operation_property (t : adic_completion_fundamentals Γ ι) (t' : adic_completion_fundamentals Γ κ) (t'' : adic_completion_fundamentals Γ ν) (hb : prime_ideal_with_homogeneous_conditions Γ b) (hn : prime_ideal_with_homogeneous_conditions Γ n) (hP : transcendence_period_bounds Γ P) (hc : flatness_data Γ c) :
    formula_in_context Γ fun a => existence_of_A_with_combined_property (P a) (ν a) (b a) (n a) (c a) :=
  bounded_degree_existence_lift K t t' hb (Φ := fun a A => slice_height_bound (P a) A (ν a) (b a) (n a) (c a)) fun Δ σ μ A hA => by
    have t₁ := index_family_pullback_morphism K μ t
    have t₂ := index_family_pullback_morphism K μ t'
    have t₃ := index_family_pullback_morphism K μ t''
    have b₁ := natural_transform_pullback_morphism K μ hb
    have n₁ := natural_transform_pullback_morphism K μ hn
    have P₁ := mv_polynomial_family_pullback_morphism K μ hP
    have c₁ := reindex_preserves_finite K μ hc
    have a := six_arg_operation_property K t₁ t₂ t₃ b₁ n₁ P₁ hA c₁
    exact a
end transcendence_main_conjectures.derivation_vanishing_independence

open arithmetical_definability.construction_data_bounded_families_cusp_forms derivation_frame_existence.primcodable_structure.parametric_vanishing_property in
theorem transcendence_main_conjectures.derivation_vanishing_independence.instance_of (K : arithmetical_definability.construction_data_bounded_families_cusp_forms.full_closure_structure) : transcendence_main_conjectures.parametric_oestreicher_conjecture := by
  intro Γ b n P hb hn hP
  have t := fin_succ_is_type_fn K hn
  have a1 := ((K.map_aeval_2 Γ _ t).2 P hP).2.2
  have a2 := bounded_nat_existence_transfer K hb (Φ := fun a M => transcendence_main_conjectures.derivation_vanishing_independence.existence_of_A_with_combined_property (P a) (Fin (b a)) (b a) (n a) (0 : Fin (M + 1))) fun Δ σ μ M hM => by
    have t₁ := index_family_pullback_morphism K μ t
    have t₂ := fin_succ_is_type_fn K hM
    have b₁ := natural_transform_pullback_morphism K μ hb
    have t₃ := fin_is_finite_family K b₁
    have n₁ := natural_transform_pullback_morphism K μ hn
    have P₁ := mv_polynomial_family_pullback_morphism K μ hP
    have z : flatness_data Δ fun u => (0 : Fin (M u + 1)) := (fin_val_definable_iff K).2 (const_nat_is_pred 0)
    have a := transcendence_main_conjectures.derivation_vanishing_independence.five_arg_operation_property K t₁ t₂ t₃ b₁ n₁ P₁ z
    exact a
  have a := implies_of_pred K a1 (pred_iff_subst a2 fun a => transcendence_main_conjectures.derivation_vanishing_independence.residue_map_eq_zero_iff_not_unit (b a) (n a) (P a))
  exact a
