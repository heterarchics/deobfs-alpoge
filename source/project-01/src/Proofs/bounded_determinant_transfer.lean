import Proofs.homogeneous_fraction_subring
import Proofs.homogeneous_eval_valuation

set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems.bounded_growth_valuation_subring

section
variable {N n a b e d r : ℕ} {A K J Ω : Type} [CommRing A] [Field K] {γ : atom_collection N n a A}

theorem implies_loc {I : Ideal (exponential_map_posdef N A)} (can : exists_good_kahler_form n a b e I γ) {φ : A →+* K} {p : Fin N → K} (on : is_pull_family I φ p) {w : Fin (n + 1) → Fin N → K}
    (hw : ∀ i, w i ∈ base_to_add_hom I φ p) : ∃ m : K, ∀ l S, m * eval₂ φ p (γ l S) = p l ^ e * ∏ t, (Matrix.of fun i j => w i (S t j)).det := by
  obtain ⟨v, c, -, sp, c0, h⟩ := can.2 K φ p on.1 on.2
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun K).1
    (show w i ∈ Submodule.span K (Set.range v) by rw [← SetLike.mem_coe, sp]; exact hw i)
  refine ⟨(Matrix.of M).det ^ a / c, fun l S => ?_⟩
  have q : ∀ t, (Matrix.of fun i j => w i (S t j)).det = (Matrix.of M).det * (Matrix.of fun i j => v i (S t j)).det := fun t => by
    rw [← Matrix.det_mul]
    congr 1
    ext i j
    simp [Matrix.mul_apply, ← hM i, Finset.sum_apply]
  rw [h, Finset.prod_congr rfl fun t _ => q t, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  field_simp

variable [Fintype J] {G : J → exponential_map_posdef N A}

theorem dependent_result (o : auxiliary_data_spectral_sl2_analytic) (can : exists_good_kahler_form n a b e (gen G) γ) (l : Fin N) : ∃ (u : ℕ) (q : J ⊕ Fin N × (Fin a → Fin (n + 1) → Fin N) → exponential_map_posdef N A),
    ∑ s, q s * Sum.elim G (fun s => γ s.1 s.2) s = (X l * 1) ^ u := by
  have : ∀ (K : Type) [Field K] (φ : A →+* K) x, is_pull_family (gen (Sum.elim G fun s : Fin N × (Fin a → Fin (n + 1) → Fin N) => γ s.1 s.2)) φ x →
      eval₂ φ x (1 : exponential_map_posdef N A) = 0 := fun K _ φ x on => by
    have z := (((o.gen N A _ _).1 K φ x).1.1 on).2
    obtain ⟨v, c, li, -, c0, h⟩ := can.2 K φ x on.1 (((o.gen N A J G).1 K φ x).1.2 ⟨on.1, fun j => z (.inl j)⟩).2
    exact absurd ((o.valuation_axiom_6 N n a e A K γ φ x v).2.1 on.1 li c 0 h fun l S => (z (.inr (l, S))).trans (by ring)) c0
  obtain ⟨u, h⟩ := (o.sat N A _).2.2.2.2.1 1 this l
  exact ⟨u, Ideal.mem_span_range_iff_exists_fun.1 h⟩

theorem gen_comp_subset (o : auxiliary_data_spectral_sl2_analytic) {B : Type} [CommRing B] (ι : A →+* B) (φ : B →+* K) (p w : Fin N → K) (h : w ∈ base_to_add_hom (gen (span_2 ι G)) φ p) :
    w ∈ base_to_add_hom (gen G) (φ.comp ι) p := fun f hf => by
  have := h (map ι f) (by rw [((o.gen N A J G).2.2.2 B ι).1]; exact Ideal.mem_map_of_mem _ hf)
  simpa only [pderiv_map, eval₂_map] using this

theorem index_type_constructor (o : auxiliary_data_spectral_sl2_analytic) (ha : 0 < a) (hG : ∀ q, (G q).IsHomogeneous d) (can : exists_good_kahler_form n a b e (gen G) γ) (j : A →+* K) (z : Fin r → Fin N → K)
    (υ : K) (l l' : Fin r → Fin N) (S : Fin r → Fin n → Fin N) (on : ∀ i q, eval₂ j (z i) (G q) = 0)
    (int : ∀ O : ValuationSubring K, (∀ c, j c ∈ O) → (∀ i, z i (l' i) ≠ 0 ∧ ∀ q, z i q / z i (l' i) ∈ O) →
      υ ^ a * ∏ i, eval₂ j (z i) (norm_tuple γ (l i) (S i)) / z i (l' i) ^ b ∈ O) {R : Ω → ℝ} {hR : ∀ ω, 1 ≤ R ω} (φ : Ω → A →+* ℂ)
    (hφ : ∀ c, (fun ω => φ ω c) ∈ power_basis_from_adjoin R hR) (p : Ω → Fin r → Fin N → ℂ) (u : Ω → ℂ) (w : Ω → Fin r → Fin (n + 1) → Fin N → ℂ)
    (T : Ω → Subring (K × ℂ)) (hT : ∀ ω, subring_second_projection_condition (T ω)) (theta_shifted_by_characteristic : ∀ ω c, (j c, φ ω c) ∈ T ω) (prime_valuation_condition_valuation_integrality_bounds_5 : ∀ ω i q, (z i q, p ω i q) ∈ T ω)
    (flow_relation : ∀ ω, (υ, u ω) ∈ T ω) (p1 : ∀ ω i, p ω i (l i) = 1) (max_valuation : ∀ ω i q, ‖p ω i q‖ ≤ ‖p ω i (l' i)‖)
    (tg : ∀ ω i s, w ω i s ∈ base_to_add_hom (gen G) (φ ω) (p ω i))
    (mollified_bound : ∀ ω i (S : Fin (n + 1) → Fin N), ‖(Matrix.of fun s t => w ω i s (S t)).det‖ ≤ ‖p ω i‖ ^ (n + 1)) :
    (fun ω => u ω * ∏ i, (Matrix.of fun s t => w ω i s ((Fin.cons (l i) (S i) : Fin (n + 1) → _) t)).det) ∈ power_basis_from_adjoin R hR := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨omega_singleton⟩⟩
  · exact bounded_by_one_in_growth_subring fun ω => isEmptyElim ω
  have t0 : ∀ ω i, p ω i (l' i) ≠ 0 := fun ω i => norm_pos_iff.1 (one_pos.trans_le (by simpa only [p1, norm_one] using max_valuation ω i (l i)))
  have g_at_base : ∀ ω i q, eval₂ (φ ω) (p ω i) (G q) = 0 := fun ω i q => (hT ω).zero _ (by rw [← on i q]; exact ev_polynomial_valuation_bound (T ω) (theta_shifted_by_characteristic ω) (prime_valuation_condition_valuation_integrality_bounds_5 ω i) (G q))
  choose m hm using fun ω i => implies_loc can (((o.gen N A J G).1 ℂ (φ ω) (p ω i)).1.2 ⟨fun h => t0 ω i (congrFun h _), g_at_base ω i⟩) (tg ω i)
  have box_power : ∀ i q, (fun ω => p ω i q / p ω i (l' i)) ∈ power_basis_from_adjoin R hR := fun i q => bounded_by_one_in_growth_subring fun ω => by
    rw [norm_div]
    exact div_le_one_of_le₀ (max_valuation ω i q) (norm_nonneg _)
  have h1 : (fun ω => u ω ^ a * ∏ i, eval₂ (φ ω) (p ω i) (norm_tuple γ (l i) (S i)) / p ω i (l' i) ^ b) ∈ power_basis_from_adjoin R hR :=
    valuation_subring_membership_criterion_bounded_growth_valuation_subring T hT (υ ^ a * ∏ i, eval₂ j (z i) (norm_tuple γ (l i) (S i)) / z i (l' i) ^ b)
      (fun ω => (T ω).mul_mem ((T ω).pow_mem (flow_relation ω) a) (product_of_pairs_in_subring _ fun i => (hT ω).map_div_2 (ev_polynomial_valuation_bound _ (theta_shifted_by_characteristic ω) (prime_valuation_condition_valuation_integrality_bounds_5 ω i) _)
        (show (z i (l' i) ^ b, p ω i (l' i) ^ b) ∈ T ω from (T ω).pow_mem (prime_valuation_condition_valuation_integrality_bounds_5 ω i (l' i)) b) (pow_ne_zero _ (t0 ω i))))
      fun O h => int O (fun c => h _ _ (hφ c) fun ω => theta_shifted_by_characteristic ω c) fun i =>
        ⟨(hT omega_singleton).map_ne_zero_2 (prime_valuation_condition_valuation_integrality_bounds_5 omega_singleton i _) (t0 omega_singleton i), fun q => h _ _ (box_power i q) fun ω => (hT ω).map_div_2 (prime_valuation_condition_valuation_integrality_bounds_5 ω i q) (prime_valuation_condition_valuation_integrality_bounds_5 ω i _) (t0 ω i)⟩
  have h2 : ∀ i, (fun ω => m ω i * p ω i (l' i) ^ b) ∈ power_basis_from_adjoin R hR := fun i => by
    obtain ⟨c, q, hq⟩ := dependent_result o can (l' i)
    have : ∑ s, ((fun ω => eval₂ (φ ω) ((p ω i (l' i))⁻¹ • p ω i) (q s)) * fun ω => m ω i * p ω i (l' i) ^ b *
        eval₂ (φ ω) ((p ω i (l' i))⁻¹ • p ω i) (Sum.elim G (fun s => γ s.1 s.2) s)) ∈ power_basis_from_adjoin R hR := by
      refine sum_mem fun s _ => mul_mem (eval_mv_poly_in_growth_subring hφ (fun q => by simpa only [div_eq_inv_mul, Pi.smul_apply, smul_eq_mul] using box_power i q) _) (bounded_by_one_in_growth_subring fun ω => ?_)
      rcases s with s | ⟨l₁, S₁⟩
      · rw [Sum.elim_inl, eval_homogeneous_scaling_integral_nullstellensatz (hG s), g_at_base]
        simp
      have v : m ω i * p ω i (l' i) ^ b * ((p ω i (l' i))⁻¹ ^ (e + a * (n + 1) + b) * eval₂ (φ ω) (p ω i) (γ l₁ S₁)) =
          m ω i * eval₂ (φ ω) (p ω i) (γ l₁ S₁) / p ω i (l' i) ^ (e + a * (n + 1)) := by
        have := t0 ω i
        rw [pow_add _ _ b, inv_pow, inv_pow]
        field_simp
      rw [Sum.elim_inr, eval_homogeneous_scaling_integral_nullstellensatz (can.1 l₁ S₁), v, hm, norm_div, norm_mul, norm_pow, norm_pow, norm_prod, pow_add]
      refine div_le_one_of_le₀ (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (max_valuation ω i l₁) _) ?_ (by positivity) (by positivity)) (by positivity)
      calc _ ≤ ∏ _t : Fin a, ‖p ω i (l' i)‖ ^ (n + 1) := by
            gcongr with t
            exact (mollified_bound ω i _).trans (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (max_valuation ω i)) _)
        _ = _ := by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
    convert this using 1
    funext ω
    have v := congrArg (eval₂ (φ ω) ((p ω i (l' i))⁻¹ • p ω i)) hq
    rw [eval₂_sum, eval₂_pow, mul_one, eval₂_X, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ (t0 ω i), one_pow] at v
    rw [Finset.sum_apply]
    refine (mul_one _).symm.trans ?_
    rw [← v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Pi.mul_apply, eval₂_mul]; ring
  refine power_root_in_growth_subring ha ?_
  convert mul_mem h1 (prod_mem fun i (_ : i ∈ Finset.univ) => h2 i) using 1
  funext ω
  rw [Pi.mul_apply, Finset.prod_apply, mul_pow, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have v := hm ω i (l i) fun _ => Fin.cons (l i) (S i)
  rw [p1, one_pow, one_mul, Finset.prod_const, Finset.card_fin] at v
  have := t0 ω i
  rw [← v, norm_tuple]
  field_simp

end

section
variable (k : Type) {A J J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {σ : monomial_kind} {m : ℕ}
  (y : Fin m → A) (G : J → exponential_map_posdef σ.N A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A)

structure full_setup_structure (β : Fin σ.q) (l' : Fin σ.r → Fin σ.N) where
  φ : A →ₐ[k] ℂ
  R : ℝ
  x : Fin σ.N' → ℂ
  w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ
  h1 : 1 ≤ R
  h2 : ∀ i, ‖φ (y i)‖ ≤ R
  h3 : is_pull_family (gen G') (φ : A →+* ℂ) x
  h4 : eval₂ (φ : A →+* ℂ) x (P.h β) ≠ 0
  h5 : ∀ i, (∀ a, w i a ∈ base_to_add_hom (gen G) (φ : A →+* ℂ) (P.scaled_y0 (φ : A →+* ℂ) β x i)) ∧ ∀ S : Fin (σ.n + 1) → Fin σ.N,
    ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖P.scaled_y0 (φ : A →+* ℂ) β x i‖ ^ (σ.n + 1)
  reduction_coordinate_height_dichotomy : ∀ i q, ‖P.scaled_y0 (φ : A →+* ℂ) β x i q‖ ≤ ‖P.scaled_y0 (φ : A →+* ℂ) β x i (l' i)‖

theorem witness_implies_main_property (h : ∀ β l', (fun s : full_setup_structure k y G G' P β l' => eval₂ (s.φ : A →+* ℂ) s.x (P.u β) / eval₂ (s.φ : A →+* ℂ) s.x (P.h β) *
    ∏ i, (Matrix.of fun a b => s.w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det) ∈ power_basis_from_adjoin (·.R) (·.h1)) : bounded_growth_of_ratios k y G G' P := by
  choose B c p h using h
  refine ⟨∑ s : Fin σ.q × (Fin σ.r → Fin σ.N), B s.1 s.2, ∑ s : Fin σ.q × (Fin σ.r → Fin σ.N), c s.1 s.2, fun φ R h1 h2 x h3 β h4 w h5 => ?_⟩
  choose l' hl using fun i => (haveI : Nonempty (Fin σ.N) := ⟨σ.l β i⟩; Finite.exists_max fun q => ‖P.scaled_y0 (φ : A →+* ℂ) β x i q‖)
  exact (h β l' ⟨φ, R, x, w, h1, h2, h3, h4, h5, hl⟩).trans (mul_le_mul
    (Finset.single_le_sum (f := fun s : Fin σ.q × (Fin σ.r → Fin σ.N) => B s.1 s.2) (fun s _ => p _ _) (Finset.mem_univ (β, l')))
    (pow_le_pow_right₀ h1 (Finset.single_le_sum (f := fun s : Fin σ.q × (Fin σ.r → Fin σ.N) => c s.1 s.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (β, l'))))
    (pow_nonneg (zero_le_one.trans h1) _) (Finset.sum_nonneg fun s _ => p _ _))

end

theorem transfer_main_property_via_subalgebra (o : auxiliary_data_spectral_sl2_analytic) (vanishing_lifting : coeff_in_support_range) {σ : monomial_kind} {k E L A J J' : Type} [Field k] [Algebra k ℂ] [Field E] [Field L] [Algebra k E] [Algebra k L]
    [Algebra E L] [IsScalarTower k E L] [CommRing A] [IsDomain A] [Algebra k A] [Fintype J] [Fintype J'] {a b c d e m κ p : ℕ} {τ : Fin p → E} {y : Fin m → E}
    {A₀ : Subalgebra k E} {G : J → exponential_map_posdef σ.N A₀} {γ : atom_collection σ.N σ.n a E} {γ₀ : atom_collection σ.N σ.n a A₀} {l₀ : Fin σ.N} {S₀ : Fin σ.n → Fin σ.N}
    {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L} {v : A →+* E} {G' : J' → exponential_map_posdef σ.N' A}
    {P : algebraic_patch_data σ A} {y₁ : Fin m → A} {ι : A₀ →+* A} (ha : 0 < a) (g : A₀ = Algebra.adjoin k (Set.range y))
    (hγ : ∀ l S, map (A₀.val : A₀ →+* E) (γ₀ l S) = γ l S) (hom : ∀ s, (G s).IsHomogeneous d) (can : exists_good_kahler_form σ.n a b e (gen G) γ₀)
    (modified_energy_functional : transcendence_structure_ideal_saturation_main_theorems b κ τ y (span_2 (A₀.val : A₀ →+* E) G) γ l₀ S₀ x D ω) (pa : auxiliary_solution_structure b (span_2 v G') (P.span_2 v) γ l₀ S₀ x D ω z)
    (inj : Function.Injective v) (sum_is_type_fn : strong_effective_nullstellensatz_c c G') (cp : v.comp ι = A₀.val) (hF : ∀ c, ∃ F : MvPolynomial (Fin m) k, ι c = aeval y₁ F) :
    bounded_growth_of_ratios k y₁ (span_2 ι G) G' P := by
  refine witness_implies_main_property k y₁ _ G' P fun β l' => ?_
  obtain ⟨m1, rho_inv_mul_eq_one, implication_chain_14⟩ := homogeneous_components_property pa inj β
  have H := fun s : full_setup_structure k y₁ (span_2 ι G) G' P β l' => vanishing_transfer_bounded_growth_valuation_subring pa vanishing_lifting inj sum_is_type_fn _ _ s.h3
  refine index_type_constructor (Ω := full_setup_structure k y₁ (span_2 ι G) G' P β l') o ha hom can ((algebraMap E L).comp (A₀.val : A₀ →+* E)) (fun i => (x i (σ.l β i))⁻¹ • x i)
    (eval₂ ((algebraMap E L).comp v) z (P.u β) / eval₂ ((algebraMap E L).comp v) z (P.h β)) (σ.l β) l' (σ.S β) (fun i s => ?_) (fun O hc hx => ?_)
    (fun s => (s.φ : A →+* ℂ).comp ι) (fun c => ?_) (fun s => P.scaled_y0 (s.φ : A →+* ℂ) β s.x)
    (fun s => eval₂ (s.φ : A →+* ℂ) s.x (P.u β) / eval₂ (s.φ : A →+* ℂ) s.x (P.h β)) (fun s => s.w)
    (fun s => lift_fraction_ring ((algebraMap E L).comp v) (s.φ : A →+* ℂ) z s.x) (fun s => homogeneous_fraction_subring_has_property (H s)) (fun s c => ?_) (fun s i t => ?_)
    (fun s => homogeneous_ratio_in_subring (H s) rho_inv_mul_eq_one m1 s.h4) (fun s i => ?_) (fun s => s.reduction_coordinate_height_dichotomy) (fun s i t => gen_comp_subset o ι _ _ _ ((s.h5 i).1 t)) fun s i => (s.h5 i).2
  · rw [eval_homogeneous_scaling_integral_nullstellensatz (hom s), ← eval₂_map]
    exact mul_eq_zero_of_right _ ((modified_energy_functional.on i).1.2 _ (Ideal.subset_span ⟨s, rfl⟩))
  · rw [product_eval_identity_bounded_growth_valuation_subring pa hγ β l' fun i => (hx i).1]
    exact omega_power_in_valuation_ring modified_energy_functional g _ l' O hc hx
  · obtain ⟨F, hF⟩ := hF c
    refine weakens_params (eval_mv_poly_in_growth_subring (φ := fun _ => algebraMap k ℂ) (fun c => constant_function_in_growth_subring _) (fun i => bounded_by_R_in_growth_subring fun s : full_setup_structure k y₁ (span_2 ι G) G' P β l' => s.h2 i) F) fun s => le_of_eq ?_
    rw [RingHom.comp_apply, hF, ← aeval_def, ← comp_aeval_apply]
    rfl
  · rw [← cp]
    exact coeff_pair_in_homogeneous_fraction_subring (ι c)
  · rw [scaled_vector_eval_ratio pa]
    exact homogeneous_ratio_in_subring (H s) ((implication_chain_14 i).2 t) m1 s.h4
  · rw [algebraic_patch_data.scaled_y0, (implication_chain_14 i).1]
    exact div_self s.h4

end ideal_saturation_main_theorems.bounded_growth_valuation_subring

namespace ideal_saturation_main_theorems
open bounded_growth_valuation_subring

theorem main_theorem_entry_point : auxiliary_data_spectral_sl2_analytic → coeff_in_support_range → descent_with_bounded_growth := by
  intro o vanishing_lifting k E L J _ _ _ _ _ _ _ _ _ N n d a b e r m p κ τ δ y A₀ G G₀ γ γ₀ l₀ S₀ x D ω ha _ m_theorem hG hγ hom can modified_energy_functional N' d' q e' q' l S G' P z pa
  obtain ⟨T, fin, hT⟩ := o.prop_finite_descent N' (r * n) d' 0 0 E (Fin q') G' pa.fg_implies_finite_span
  refine ⟨T, fin, fun A τ₁ y₁ G₁ galois_group_eq P₁ _ bounded_growth_subalgebra _ hy e1 e2 phi_preserves_sum_condition => ?_⟩
  have inj : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have inj₀ : Function.Injective (A₀.val : A₀ →+* E) := Subtype.val_injective
  have sum_is_type_fn := (hT A A.val galois_group_eq inj (fun t h => ⟨⟨t, bounded_growth_subalgebra h⟩, rfl⟩) e2).2.1
  obtain ⟨ι, cp, hF⟩ := hom_to_matroid m_theorem.gen hy
  have bounded_rational_projection_from_linear_map : span_2 ι G₀ = G₁ := funext fun s => map_injective _ inj (by rw [span_2, map_map, cp]; exact (congrFun hG s).trans (congrFun e1 s).symm)
  subst e2 phi_preserves_sum_condition hG bounded_rational_projection_from_linear_map
  exact transfer_main_property_via_subalgebra (σ := ⟨N, n, d, N', d', r, q, e', l, S⟩) o vanishing_lifting ha m_theorem.gen hγ (fun s => IsHomogeneous.of_map inj₀ (hom s)) can modified_energy_functional pa inj sum_is_type_fn cp hF

end ideal_saturation_main_theorems
