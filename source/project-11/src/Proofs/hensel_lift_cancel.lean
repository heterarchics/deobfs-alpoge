import Proofs.subst_eval_ring_hom_commutes

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open bounded_height_framework MvPolynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V witt_vector_height_assembly.step_finite_decomposition bounded_height_framework.V.algebraic_independence_bounding
  auxiliary_polynomial_data_multivariate_polynomial_homogeneous
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

theorem unit_power_cancellation_hensel_lift_transcendence {S : Type} [CommRing S] {U Λ : Sˣ} {P P' X π β : S} {a a' : ℤ} {l θ N : ℕ}
    (hP : IsUnit P)
    (h₁ : P * (U ^ a : Sˣ) * π = P' * (U ^ a' : Sˣ))
    (h₂ : P ^ l * β = X * P' ^ l * (U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) : Sˣ)) :
        β * Λ ^ θ * U ^ N = X * π ^ l := by
  refine (((hP.mul (U ^ a).isUnit).pow l).mul_right_inj).1 ?_
  have e : U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) * ((U ^ a) ^ l * U ^ N * Λ ^ θ) =
      (U ^ a') ^ l := by
    rw [zpow_neg, zpow_natCast, mul_mul_mul_comm, inv_mul_cancel, mul_one, ← zpow_natCast,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
    congr 1
    ring
  generalize U ^ (l * (a' - a) - N) * Λ ^ (-(θ : ℤ)) = Z at h₂ e
  have e' := congrArg Units.val e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at e'
  rw [mul_left_comm _ X, ← mul_pow, h₁, mul_pow, mul_pow, ← e']
  linear_combination (((U ^ a : Sˣ) : S) ^ l * U ^ N * Λ ^ θ) * h₂

theorem main_3 : main_implication_chain_hensel_lift_transcendence := by
  classical
  intro hS _ h_intro_17 h_smooth_number_bound hT σ γ Φ ψ _ _ s r r' K δ l y l' 𝓛 𝓜 𝒩 j I D W hr hK hy hl h_good_regime p _ hp c hc
      Ω _ _ T Θ v existence_special_eigenvector hinj
  have degree_param : Fintype.card (σ ⊕ Fin r) ≤ K := by
    rwa [Fintype.card_sum, ← Fintype.card_congr 𝒩.ε, Fintype.card_fin, Fintype.card_fin]
  have two : 0 < 2 ^ l := by positivity
  have local_approximation_and_group_action : K * D ≤ W := Nat.mul_le_mul_right D (Nat.le_mul_of_pos_right K two)
  have K1 : 1 ≤ K := by omega
  have D2 : 2 ≤ D := by omega
  have h_le_mul : D ≤ W := (Nat.le_mul_of_pos_left D K1).trans local_approximation_and_group_action
  have bounded_polynomial_systems : W ≤ K * W := Nat.le_mul_of_pos_left W K1
  have cardinality_bound : Fintype.card (σ ⊕ Fin r) * (D + 1) ≤ 2 * W :=
      (Nat.mul_le_mul degree_param (by omega : D + 1 ≤ 2 * D)).trans (by linarith)
  let φ := WittVector.map (p := p) (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω)
  let cc := WittVector.constantCoeff (p := p) (R := Ω)
  have name : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (v : Φ → S) (o : Option Φ),
      f (o.elim 0 v) = o.elim 0 (f ∘ v) := fun f v o => o.rec (map_zero f) fun _ => rfl
  obtain ⟨⟨-, a₂, a₃, -, a₅, -⟩, ⟨-, -, -, a₇, -⟩, a₈⟩ := h_good_regime _ _ T Θ v (ring_hom_preserves_ideal_vanishing φ hc) existence_special_eigenvector
  obtain ⟨⟨b₁, -, b₃, b₄, h_b3_prop, b₆⟩, ⟨-, -, h_b6, -, b₈, obtain_component_2⟩, -⟩ :=
    h_good_regime _ _ _ _ _ (ring_hom_preserves_ideal_vanishing cc (ring_hom_preserves_ideal_vanishing φ hc)) (ring_hom_preserves_solution cc existence_special_eigenvector)
  simp only [matrix_data_bundle.map, ← name cc] at a₂ a₃ a₅ a₇ b₁ b₃ b₄ h_b3_prop b₆ h_b6 b₈ obtain_component_2
  set x : witt_vector_family p (σ ⊕ Fin r) Ω := fun l => (𝒩.name.x l).elim 0 v
  have holds_quadratic_form_packing_bounds : ∀ P, number_field_height_closure.witt_eval_hom_number_field_height_closure p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x (height_bound_framework_3.recursive_height_bound_chain.subst (c ∘ j) P) =
      mv_polynomial_eval_hom_multivariate_polynomial_homogeneous (φ ∘ c ∘ j) x P := eval2_subst_eq_eval2_composed φ _ x
  obtain ⟨Q, hQ⟩ := h_intro_17 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) σ (Fin r)
      (fun i => height_bound_framework_3.recursive_height_bound_chain.subst (c ∘ j) (𝓛.ρ i)) K δ l y
      (by simpa using hr) degree_param
    (fun i => by
      have := (a₃ i).2
      rwa [Function.comp_assoc, ← map_subst_eq_subst_map, totalDegree, support_map_of_injective _
        (WittVector.map_injective _ (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω).injective)] at this)
    ((mul_comm _ _).trans_le ((Nat.mul_le_mul (Nat.le_mul_of_pos_left _ K1) D2).trans hp.le)) hy
  rw [Fintype.card_fin, ← hl] at hQ
  let P : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
      Sum.elim (fun i => rename (Sum.map id .inl) (𝓛.R i)) 𝓛.ρ
  have mem : ∀ i, Sum.inl i ∉ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) →
      i ∉ Finset.univ.map 𝓛.e := fun i h h' => h (by simpa using h')
  have weight_ideal := h_smooth_number_bound p (2 ^ l) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω _ _ (Finset.univ.map (𝓛.e.trans Function.Embedding.inl))
    (fun i => height_bound_framework_3.recursive_height_bound_chain.subst (c ∘ j) (P i)) x
        (fun l k => (x l).coeff 0 * cc ((𝒩.name.A l k).elim 0 v))
    (by
      rintro (i | i) hi k _ <;> rw [holds_quadratic_form_packing_bounds] <;> refine congrArg (WittVector.coeff · k) ?_
      exacts [(eval_rename_inl_compose _ _ _).trans (a₅ i (mem i hi)), (a₃ i).1])
    (by
      have e : ∀ P, aeval
          (fun l => (x l).coeff 0) (height_bound_framework_3.recursive_height_bound_chain.subst
              (WittVector.constantCoeff ∘ c ∘ j) P) =
          mv_polynomial_eval_hom_multivariate_polynomial_homogeneous ((cc ∘ φ ∘ c) ∘ j) (fun l => cc (x l)) P := eval2_subst_eq_eval2_composed _ _ _
      simp only [jacobian_nondegeneracy_algebraic_independence_bounding, map_subst_eq_subst_map, pderiv_subst_eq_pderiv_inr, e]
      refine ⟨?_, fun w h₀ h => kernel_trivial_on_sigma_inr b₄
        (congrFun (Matrix.eq_zero_of_mulVec_eq_zero b₆.ne_zero (v := fun i => w (.inl i))
            (funext fun i => ?_))) fun i => ?_⟩
      · rintro (i | i) hi
        exacts [(eval_rename_inl_compose _ _ _).trans (h_b3_prop i (mem i hi)), (b₃ i).1]
      · by_cases hi : i ∈ Finset.univ.map 𝓛.e
        · simpa [Matrix.mulVec, dotProduct, -Finset.mem_map, hi] using h₀ (.inl i)
              (by simpa using hi)
        · have := h (.inl i) (by simpa using hi)
          simp only [mul_comm (w _)] at this
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, if_neg hi]
          exact (pderiv_rename_inl_sum_eq _ _ _ _).symm.trans this
      · exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (h (.inr i) (by simp)))
    (by
      have ex : ∀ l : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))), ∃ i,
          .inl (𝓛.e i) = l.1 :=
        fun l => let ⟨i, _, h⟩ := Finset.mem_map.1 l.2; ⟨i, h⟩
      choose g hg using ex
      let G : (tree_node_tree_pullback_submodule fun _ : Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) =>
        2 ^ l + 1) → tree_node_tree_pullback_submodule fun _ : Fin 𝓛.s => 2 ^ l + 1 := fun w => ⟨(g w.1.1, w.1.2), w.2⟩
      have inj : Function.Injective G := fun w w' h => Subtype.ext (Prod.ext
        (Subtype.ext ((hg _).symm.trans ((congrArg (fun t => Sum.inl (𝓛.e t.1.1)) h).trans (hg _))))
            (congrArg (·.1.2) h))
      intro A A' h
      refine rename_injective G inj (hinj ?_)
      have e : (fun w => (T w.1.1).coeff w.1.2) ∘ G = fun w => (x w.1.1).coeff w.1.2 :=
        funext fun w => congrArg (·.coeff w.1.2) ((a₂ _).symm.trans (congrArg x (hg _)))
      rw [ev, aeval_rename, aeval_rename, e]
      exact h)
    (by
      simp only [pderiv_subst_eq_pderiv_inr, holds_quadratic_form_packing_bounds]
      rintro (i | i) hi k
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (map_rename_eq_rename_map cc _ _ _)).trans
          ((pderiv_rename_inl_sum_eq _ _ _ _).trans (b₈ k i (mem i hi)))
      · exact (Finset.sum_congr rfl fun l _ => congrArg (· * _) (map_rename_eq_rename_map cc _ _ _)).trans
            (h_b6 k i))
  obtain ⟨Q', h_prob_indep_3, hq_bound_2, hR⟩ := hT p (2 ^ l) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω σ _ r' r D W l' _ Q x
      (fun l k => cc ((𝒩.name.A l k).elim 0 v))
    (fun q => (𝒩.name.ν q.1 q.2).elim 0 v) hQ (fun i => (holds_quadratic_form_packing_bounds _).trans (a₃ i).1)
    (by
      refine ne_of_eq_of_ne ?_ b₄.ne_zero
      exact (eval₂_comp_left cc φ x _).trans
          ((eval2_subst_matrix_det _ _ _ _).trans (eval2_subst_matrix_det (RingHom.id Ω) _ _ _).symm))
    (fun l => (b₁ l).ne_zero) weight_ideal
    (fun i a => by
      simp only [pderiv_subst_eq_pderiv_inr, holds_quadratic_form_packing_bounds, mul_assoc]
      exact (map_sum cc _ _).symm.trans ((congrArg cc (a₇ a i)).trans (map_zero cc)))
    (comb_factorization_exists obtain_component_2)
  obtain ⟨-, -, -, gen, -, -, -, sub⟩ := hS p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (2 ^ l + 1) Φ Ω v
  have ins : ∀ o : Option Φ, valuation_filtration_witt_vectors.witt_coefficient_membership_valuation_filtration_witt_vectors p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (2 ^ l + 1) v (1 : ℕ) (o.elim 0 v) :=
      fun o =>
    o.rec (fun _ _ => by simp) fun a => by simpa using gen a
  obtain ⟨Q₀, h_sub_bound, e₁⟩ := sub _ (Sum.elim x fun q => (𝒩.name.ν q.1 q.2).elim 0 v) 1 _
    (fun i => i.rec (fun _ => ins _) fun _ => ins _) ⟨Q', h_prob_indep_3, rfl⟩
  change ev _ _ v Q₀ = ev _ _ _ Q' at e₁
  refine ⟨Q₀, mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h_sub_bound a ha).trans ?_, e₁ ▸ hq_bound_2, fun f => ?_⟩
  · rw [Nat.cast_one, one_mul]
    exact Nat.cast_le.2 (by linarith)
  obtain ⟨L₁, L₂, L₃⟩ := (a₈ f).1.1
  generalize hκ : 𝒩.adjoin_subalgebra f = κ at L₁ L₂ L₃
  have e0 : ¬ (p : ℤ) ∣ if κ.kind = 1 then κ.e κ.i₀ else 1 := fun h => by
    split_ifs at h with hk
    · exact L₃ hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h ((L₁ _).trans_lt hp))
    · exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 h))
  obtain ⟨R, h_r_exists, group_convolution_form⟩ := hR κ.e (if κ.kind = 2 then 1 else 0) (κ.degree_bound_from_kind D W) _ (by
    rcases (by omega : κ.kind = 0 ∨ κ.kind = 1 ∨ κ.kind = 2) with h | h | h <;> rw [reduction_problem_data.degree_bound_from_kind, h]
    exacts [.inl ⟨L₂ h, rfl, rfl⟩, .inr (.inl ⟨⟨κ.i₀, by rwa [if_pos h] at e0⟩, rfl, rfl⟩),
        .inr (.inr ⟨rfl, rfl⟩)]) e0
  obtain ⟨R', h_exists_7, hR'⟩ := exists_witt_vector_scaling hS
    (Sum.elim 1 fun o : Option (Fin r) => o.elim 1 fun _ => if κ.real then 2 ^ (s + r) else 1) h_r_exists
  refine ⟨R', mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h_exists_7 a ha).trans (Nat.cast_le.2 ?_),
      fun Ω' _ _ _ _ u => ?_⟩
  · have := (Finset.sum_le_card_nsmul _ _ W fun l _ => L₁ l).trans (Nat.mul_le_mul_right W degree_param)
    linarith
  clear weight_ideal hR hQ gen sub ins a₂ a₃ a₅ a₇ a₈ b₁ b₃ b₄ h_b3_prop b₆ h_b6 b₈ obtain_component_2 mem holds_quadratic_form_packing_bounds hinj hy hl
      h_intro_17 h_smooth_number_bound hT
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω').injective p
  let χ := WittVector.map (p := p) (algebraMap Ω Ω')
  let cc' := WittVector.constantCoeff (p := p) (R := Ω')
  have sat := ring_hom_preserves_ideal_vanishing χ (ring_hom_preserves_ideal_vanishing φ hc)
  obtain ⟨⟨c₁, -⟩, -, c₂⟩ := h_good_regime _ _ _ _ _ sat (ring_hom_preserves_solution χ existence_special_eigenvector)
  obtain ⟨⟨d₁, -, -, d₂, -⟩, ⟨-, d₃, h_dvd_trans, eta_l_sq_nonneg, -, scaled_lambda_le⟩, h_triple_2⟩ :=
    h_good_regime _ _ _ _ _ (ring_hom_preserves_ideal_vanishing cc' sat) (ring_hom_preserves_solution cc' (ring_hom_preserves_solution χ existence_special_eigenvector))
  obtain ⟨reg, hβ, hE⟩ := c₂ f
  obtain ⟨obtain_witness, -, h_disjoint_surj_2⟩ := h_triple_2 f
  rw [hκ] at reg hβ hE obtain_witness h_disjoint_surj_2
  replace hβ := hβ.spec u
  replace hE := fun i => (hE i).spec u
  have ad := key_estimation_bound κ _ obtain_witness _ _ _ (e₀ := ((if κ.kind = 1 then κ.e κ.i₀ else 1 : ℤ) : Ω'))
      (by split_ifs <;> simp)
    (fun h => e0 ((CharP.intCast_eq_zero_iff Ω' p _).1 h))
    (fun i => (h_disjoint_surj_2 i).spec fun j => Units.map (cc' : _ →* Ω') (u j)) fun a => by
      generalize (𝒩.name.map fun o => o.elim 0 (cc' ∘ χ ∘ v)) = z at d₁ d₂ d₃ h_dvd_trans eta_l_sq_nonneg scaled_lambda_le
      obtain ⟨b, b', h⟩ := comb_factorization_exists scaled_lambda_le fun i => z.V (.inl i) a
      refine ⟨b, b', fun l => sub_eq_zero.1 ((mul_eq_zero.1 (congrFun (kernel_trivial_on_sigma_inr d₂
        (w := fun l => z.x l * (z.V l a - (∑ k, z.A l k * b k + ∑ a, z.ν l a * b' a)))
        (fun i => by rw [← h, sub_self, mul_zero]) fun i => ?_) l)).resolve_left (d₁ l).ne_zero)⟩
      simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← mul_assoc _ _ (b _), ← mul_assoc _ _ (b' _)]
      rw [Finset.sum_comm (γ := σ ⊕ Fin r), Finset.sum_comm (γ := σ ⊕ Fin r)]
      simp only [← Finset.sum_mul, d₃ _ i, h_dvd_trans _ i, eta_l_sq_nonneg _ i, zero_mul, Finset.sum_const_zero,
          add_zero, sub_zero]
  simp only [← ring_hom_commutes_elim cc', matrix_data_bundle.map, ← name cc', ← name χ] at ad
  have hx : witt_vector_family.map (algebraMap Ω Ω') x = (𝒩.name.map fun o => o.elim 0 (χ ∘ v)).x :=
      funext fun l => name χ v _
  generalize (𝒩.name.map fun o => o.elim 0 (χ ∘ v)) = z at c₁ reg hβ hE hx
  obtain ⟨E, h_k_exists⟩ : ∃ E, E = 𝒩.classes.indicator_map (χ ∘ v) u f := ⟨_, rfl⟩
  have h_inclusion_matrix : ∀ i, (𝒩.classes.z f i).elim 0 (monomial_evaluation_witt_vector_approximation_2 (χ ∘ v) u) = E i := fun i => by rw [h_k_exists]; rfl
  simp only [h_inclusion_matrix] at hE ad
  have h₁ : E (.inl (.inl (.inl none))) = u (false, κ.real) := by
    simpa [reduction_problem_data.indicator_map] using hE (.inl (.inl (.inl none)))
  have h₂ := fun l => hE (.inl (.inl (.inl (some l))))
  have h₃ := fun l => hE (.inl (.inl (.inr l)))
  have h₄ : E (.inr none) = u (true, κ.real) := by simpa [reduction_problem_data.indicator_map] using hE (.inr none)
  have h₅ := fun j => hE (.inr (some j))
  simp only [reduction_problem_data.indicator_map, reduction_problem_data.power_param, one_mul, zpow_zero, mul_one] at h₂ h₃ h₅ hβ
  generalize u (false, κ.real) = U at h₁ h₂ h₃ h₅ hβ hE ad
  generalize u (true, κ.real) = Λ at h₄ hβ hE
  clear d₁ d₂ d₃ h_dvd_trans eta_l_sq_nonneg scaled_lambda_le h_triple_2 c₂ obtain_witness h_disjoint_surj_2 h_good_regime hS name h_inclusion_matrix sat h_prob_indep_3 h_sub_bound h_r_exists h_exists_7 two local_approximation_and_group_action K1 D2
      h_le_mul bounded_polynomial_systems cardinality_bound degree_param hK hr
  clear hq_bound_2 e0 L₁ L₂ L₃ existence_special_eigenvector hc hp hκ P Q
  let π : Option (Fin r) → WittVector p Ω' :=
      fun o => o.elim 1 (fun _ => if κ.real then 2 ^ (s + r) else 1) * E (.inr o)
  have telescoping_sum_difference_matrix_determinant_abel_summation : ∀ j : Fin r, κ.reduction_leading_minor z (j.natAdd s).castSucc * (U ^ κ.kind_one_indicator (s + j) : _ˣ) * π
      (some j) = κ.reduction_leading_minor z (j.natAdd s).succ * (U ^ κ.kind_one_indicator (s + j + 1) : _ˣ) := fun j => by
    rw [← sub_add_cancel (κ.kind_one_indicator (s + j + 1)) (κ.kind_one_indicator (s + j)), zpow_add, Units.val_mul,
      ← mul_assoc (κ.reduction_leading_minor z (j.natAdd s).succ), ← h₅]
    simp only [π, Option.elim]
    ring
  rw [e₁, step_finite_decomposition.scaled_left_sum, hR', group_convolution_form Ω' (fun l => E (.inl (.inl (.inl (some l)))))
    (fun l => E (.inl (.inl (.inr l)))) U (𝒩.classes.power_param (χ ∘ v) u f)
        (fun q => E (.inl (.inr q))) π (U.isUnit.map cc').ne_zero ?_ ?_ ?_ ?_ ?_ ?_]
  · refine congrArg (_ * ev _ _ · R) (funext ?_)
    rintro ((((_ | l) | l) | q) | (_ | j)) <;> simp [← h₁, h_k_exists, π, apply_ite Int.cast] <;> rfl
  · rintro (_ | j)
    · simp only [π, h₄, Option.elim, one_mul]
      exact (Λ.isUnit.map cc').ne_zero
    · have := (reg.2.2 (j.natAdd s).succ).mul (U ^ κ.kind_one_indicator (s + j + 1)).isUnit
      rw [← telescoping_sum_difference_matrix_determinant_abel_summation] at this
      exact ((isUnit_of_mul_isUnit_right this).map cc').ne_zero
  · intro l
    rw [h₂, ← mul_assoc, mul_comm _ (z.x l), h₃, ← Units.val_mul, ← zpow_add]
    split_ifs <;> simp
  · intro l
    rw [hx, h₂, mul_left_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 3
    omega
  · intro hε a
    have hk : κ.kind ≠ 1 := fun h => hε (by rw [h]; rfl)
    rcases a with a | j
    · simpa [reduction_problem_data.indicator_map] using hE (.inl (.inr (none, .inl a)))
    · simpa [reduction_problem_data.indicator_map, hk, (reg.2.2 _).ne_zero] using hE (.inl (.inr (none, .inr j)))
  · refine (congrArg (sc_good_map_lattice _ _ _) (funext fun o =>
        (map_mul cc' _ _).trans (congrArg (· * _) ?_))).mpr ad
    rcases o with _ | j <;> simp only [Option.elim, apply_ite cc', map_pow, map_ofNat, map_one]
  · have := telescope (fun j : Fin (r + 1) =>
        κ.reduction_leading_minor z ⟨s + j, by omega⟩ * (U ^ κ.kind_one_indicator (s + j) : _ˣ)) _ telescoping_sum_difference_matrix_determinant_abel_summation
    change κ.reduction_leading_minor z ⟨s, _⟩ * (U ^ κ.kind_one_indicator s : _ˣ) * _ =
        κ.reduction_leading_minor z (Fin.last _) * (U ^ κ.kind_one_indicator (s + r) : _ˣ) at this
    rw [hx, show π none = Λ from (one_mul _).trans h₄]
    exact unit_power_cancellation_hensel_lift_transcendence (reg.2.2 _) this hβ

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
