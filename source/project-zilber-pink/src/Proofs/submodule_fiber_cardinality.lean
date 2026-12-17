import Proofs.quadratic_form_bounded_approx
import Proofs.iterated_power_tower
import Proofs.weierstrass_l_submodule

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.submodule_fiber_cardinality_bounds
open Matrix Complex MvPolynomial Filter Topology matrix_quadratic_form_bounds
open approximation_growth_bounds (re_im_in_power_of_W degree_bound_closure_properties_approximation_growth_bounds complex_valued_function parametrization_conditions Le)
open matrix_quadratic_form_bounds.N (reduced_triangular_form_membership)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem rational_nullspace_is {ι : Type} [Fintype ι] (U : Submodule ℂ (ι → ℂ)) : ∃ a : Matrix ι ι ℂ, ∀ x, a *ᵥ x = 0 ↔ x ∈ U := by
  classical
  obtain ⟨π, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.toMatrix' (LinearMap.id - U.subtype ∘ₗ π), fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, sub_eq_zero]
  exact ⟨fun h => h.symm.subst (motive := (· ∈ U)) (π x).2, fun h => (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, h⟩)).symm⟩
theorem zmod_char_group_homomorphism {α β : Type} {s : Finset α} (t : Finset β) (f : α → β) (h : ∀ a ∈ s, f a ∈ t) {n : ℕ}
    (k : ∀ Q ⊆ s, (∀ x ∈ Q, ∀ x' ∈ Q, f x = f x') → Q.card ≤ n) : s.card ≤ n * t.card := by
  classical
  exact Finset.card_le_mul_card_image_of_maps_to h n fun y _ => k _ (Finset.filter_subset _ _)
    fun x m x' m' => (Finset.mem_filter.1 m).2.trans (Finset.mem_filter.1 m').2.symm
variable (h_degree_bound_3 : degree_bound_closure_properties_approximation_growth_bounds) (matrix_to_complex : transcendence_approximation_main.existence_of_bound_fast_growing_bounds_algebraic_2)
include h_degree_bound_3 matrix_to_complex
theorem lift_map_ring_equiv_compat {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] {c D : ℕ} {K : zero_count_main.local_data_structure_local_embedding_approximation_2 c} {L : List (zero_count_main.bracket_structure κ)} (ok : K.ok (2 * D) L)
    {H : ν → complex_valued_function κ} (h : ∀ a, re_im_in_power_of_W L D (H a)) (z : {x | ∀ a, H a x = 0}.Countable) (P : Finset (κ → ℝ))
    (hP : ∀ x ∈ P, ∀ a, H a x = 0) : P.card ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness (c + 11) (2 * D) := by
  have w := fun a => ((h_degree_bound_3 κ L D 0 _ 0).2.2.1 (h a)).2.2.2
  have cl : IsClosed {x | ∀ a, H a x = 0} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun a => isClosed_eq (((w a).2.2 _ (K.out ok).2.2.1).1 0).continuous continuous_const
  have e : ∀ x, (∑ a, fun x => ‖H a x‖ ^ 2) x = 0 ↔ x ∈ {x | ∀ a, H a x = 0} := fun x => by
    rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp
  replace hP : ↑P ⊆ {x | ∀ a, H a x = 0} := hP
  generalize {x | ∀ a, H a x = 0} = Z at *
  have k : ∀ Q : Finset (κ → ℝ), ↑Q ⊆ {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p} → Q.card ≤ zero_count_main.iterated_power_tower_bounded_height_finiteness (c + 11) (2 * D) := fun Q hQ => by
    have := matrix_to_complex c K κ (2 * D) L (∑ a, fun x => ‖H a x‖ ^ 2) ∅ 1 Q ⟨ok, sum_mem fun a _ => (w a).1, le_rfl,
      fun p => ⟨C ((∑ a, fun x => ‖H a x‖ ^ 2) p), (totalDegree_C _).trans_le (Nat.zero_le _), fun x => by
        rw [Finset.piecewise_empty, eval_C]⟩, fun p m => ⟨(e p).2 (hQ m).1, fun _ u => absurd u (Finset.notMem_empty _), fun p' _ =>
          ⟨fun _ _ => by
            rw [Finset.piecewise_empty]
            exact (hQ m).2.mono fun x u v _ i _ => congrFun (u ((e x).1 v)) i, fun u => funext fun i => u i (Finset.notMem_empty i)⟩⟩⟩
    rwa [Real.one_rpow, mul_one, Finset.card_empty, zero_add, Nat.cast_le] at this
  have f : {p ∈ Z | ∀ᶠ x in 𝓝 p, x ∈ Z → x = p}.Finite := by_contra fun n =>
    let ⟨Q, u, v⟩ := Set.Infinite.exists_subset_card_eq n (zero_count_main.iterated_power_tower_bounded_height_finiteness (c + 11) (2 * D) + 1)
    Nat.not_succ_le_self _ (v.ge.trans (k Q u))
  have := cl.completeSpace_coe
  have := z.to_subtype
  refine k P fun p m => closure_minimal ?_ (f.isClosed.preimage continuous_subtype_val) (dense_iUnion_interior_of_closed
    (fun q : Z => isClosed_singleton (x := q)) (Set.iUnion_of_singleton Z) ⟨p, hP m⟩)
  refine Set.iUnion_subset fun q y u => ?_
  obtain rfl : y = q := interior_subset (s := {q}) u
  rw [mem_interior_iff_mem_nhds, nhds_subtype] at u
  exact ⟨y.2, ((eventually_comap (p := (· = y))).1 u).mono fun x u m => congrArg Subtype.val (u ⟨x, m⟩ rfl)⟩

theorem p_adic_lift_bound (l1 : inverse_sq_list) {g M b₁ b : ℕ} (t : parametrization_conditions g M b₁) (hb : b₁ ≤ b) (hg : g ≤ b) (v : indexed_function g ℝ) (N : ℝ) (U : Submodule ℂ (separating_model_data g M → ℂ))
    (z : {σ ∈ symm_implies g | primrec_fst_of_tuple v (cast_to_complex σ) = N • cast_to_complex σ ∧ rational_theta_series M σ ∈ U}.Countable) (P : Finset (triplet_structure g))
    (hP : ∀ σ ∈ P, reduced_triangular_form_membership σ ∧ primrec_fst_of_tuple v (cast_to_complex σ) = N • cast_to_complex σ ∧ rational_theta_series M σ ∈ U) : P.card ≤ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 25 (2 * (1 + b + 2 * (b * b))) := by
  classical
  obtain ⟨J, _, _, L, K, τ, s, c1, c2, -, main_result_step_three, linear_bound_coefficient, main_result_final, main_classification_result, secondary_classification_result⟩ := t
  obtain ⟨a, ha⟩ := rational_nullspace_is U
  have al := zero_count_main.A.number_field_extension_bound_main.1
  have ok := c2 (J ⊕ fin_g_coproduct g × fin_g_coproduct g) .inl (2 * (1 + b + 2 * (b * b))) (by omega) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul hg hg])
  have pl : ∀ f, re_im_in_power_of_W L b₁ f → re_im_in_power_of_W (L.map (zero_count_main.pull (Function.Embedding.inl (β := fin_g_coproduct g × fin_g_coproduct g)))) b₁ fun x => f (x ∘ .inl) := fun f u =>
    ⟨(al J L 0 b₁).2.2.1 _ _ _ u.1, (al J L 0 b₁).2.2.1 _ _ _ u.2⟩
  generalize L.map (zero_count_main.pull (Function.Embedding.inl (β := fin_g_coproduct g × fin_g_coproduct g))) = L' at ok pl
  obtain ⟨D, hD, d1⟩ : ∃ D, 1 + b + 2 * (b * b) = D ∧ 1 + b₁ ≤ D := ⟨_, rfl, by omega⟩
  rw [hD] at ok ⊢
  have co : ∀ q, re_im_in_power_of_W L' 1 fun x => (x (.inr q) : ℂ) := fun q => by
    simpa only [eval_X] using (h_degree_bound_3 _ L' 1 0 0 0).2.1 _ ((al _ L' 0 1).2.2.2.2.1 (X (.inr q)) (totalDegree_X _).le)
  have cs := fun D z => (h_degree_bound_3 _ L' D 0 0 0).1 z
  have mu : ∀ {n n' f f'}, re_im_in_power_of_W L' n f → re_im_in_power_of_W L' n' f' → n + n' ≤ D → re_im_in_power_of_W L' D fun x => f x * f' x := fun {n n' f f'} u w le =>
    ((h_degree_bound_3 _ L' (n + n') D _ 0).2.2.1 (((h_degree_bound_3 _ L' n n' f f').2.2.1 u).2.2.1 w)).1 le
  have ad : ∀ {f f'}, re_im_in_power_of_W L' D f → re_im_in_power_of_W L' D f' → re_im_in_power_of_W L' D fun x => f x + f' x := fun {f f'} u => ((h_degree_bound_3 _ L' D 0 f f').2.2.1 u).2.1
  have trace_zero_sl2_subalgebra : ∀ {ι : Type} [Fintype ι] {f : ι → complex_valued_function _}, (∀ i, re_im_in_power_of_W L' D (f i)) → re_im_in_power_of_W L' D fun x => ∑ i, f i x := fun {ι _ f} u => by
    have := Finset.sum_induction (s := Finset.univ) f (re_im_in_power_of_W L' D) (fun _ _ => ad) (cs D 0) fun i _ => u i
    rwa [Finset.sum_fn] at this
  have om : ∀ p j, re_im_in_power_of_W L' b₁ fun x => fromRows (τ (x ∘ .inl)) (1 : triplet_structure g) p j := Sum.rec (fun i j => pl _ (main_classification_result i j)) fun i j => cs _ ((1 : triplet_structure g) i j)
  obtain ⟨H, h1, h2⟩ : ∃ H : (fin_g_coproduct g × Fin g) ⊕ (fin_g_coproduct g × fin_g_coproduct g) ⊕ separating_model_data g M → complex_valued_function (J ⊕ fin_g_coproduct g × fin_g_coproduct g), (∀ k, re_im_in_power_of_W L' D (H k)) ∧ ∀ x,
      (∀ k, H k x = 0) ↔ (of fun i j => x (.inr (i, j))) = cast_to_complex (τ (x ∘ .inl)) ∧ primrec_fst_of_tuple v (of fun i j => x (.inr (i, j))) =
        N • (of fun i j => x (.inr (i, j))) ∧ rational_theta_series M (τ (x ∘ .inl)) ∈ U := by
    refine ⟨Sum.elim (fun p x => ∑ q, (x (.inr (p.1, q)) : ℂ) * fromRows (τ (x ∘ .inl)) (1 : triplet_structure g) q p.2 +
        -I * fromRows (τ (x ∘ .inl)) (1 : triplet_structure g) p.1 p.2) (Sum.elim (fun k x => ∑ q, (v k q : ℂ) * x (.inr q) + -(N : ℂ) * x (.inr k))
      fun k x => ∑ i, a k i * (s (x ∘ .inl) * rational_theta_series M (τ (x ∘ .inl)) i)), ?_, fun x => ?_⟩
    · rintro (p | k | k)
      exacts [ad (trace_zero_sl2_subalgebra fun q => mu (co _) (om _ _) d1) (mu (cs 1 _) (om _ _) d1),
        ad (trace_zero_sl2_subalgebra fun q => mu (cs b₁ _) (co _) (by omega)) (mu (cs b₁ _) (co _) (by omega)), trace_zero_sl2_subalgebra fun i => mu (cs 1 _) (pl _ (secondary_classification_result i)) d1]
    rw [Sum.forall, Sum.forall, ← ((l1 g).1 _ (linear_bound_coefficient _).1).2.2.2.2, ← U.smul_mem_iff (linear_bound_coefficient (x ∘ .inl)).2, ← ha, is_eigenvalue_condition, ← Matrix.ext_iff,
      ← Matrix.ext_iff, funext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (and_congr (forall₂_congr fun i j => ?_) Iff.rfl)
    · rw [Sum.elim_inl, neg_mul, add_neg_eq_zero]
      rfl
    · rw [Sum.elim_inr, Sum.elim_inl, neg_mul, add_neg_eq_zero, ← ofReal_inj]
      simp only [primrec_fst_of_tuple, of_apply, Matrix.smul_apply, smul_eq_mul, ofReal_sum, ofReal_mul]
  choose! tt ht using fun p hp => main_result_final p (hP p hp).1
  have := lift_map_ring_equiv_compat h_degree_bound_3 matrix_to_complex ok h1 (Set.MapsTo.countable_of_injOn (f := fun x => τ (x ∘ .inl))
    (t := {σ ∈ symm_implies g | primrec_fst_of_tuple v (cast_to_complex σ) = N • cast_to_complex σ ∧ rational_theta_series M σ ∈ U})
    (fun x u => let ⟨p, q, r⟩ := (h2 x).1 u; ⟨(linear_bound_coefficient _).1, by rwa [← p], r⟩) (fun x u y w e => funext (Sum.rec (congrFun (main_result_step_three e))
      fun q => congrFun₂ (((h2 x).1 u).1.trans ((congrArg cast_to_complex e).trans ((h2 y).1 w).1.symm)) q.1 q.2)) z)
    (P.image fun σ => Sum.elim (tt σ) fun q => cast_to_complex σ q.1 q.2) (Finset.forall_mem_image.2 fun σ m => (h2 _).2 (by
      rw [Sum.elim_comp_inl, ht σ m]
      exact ⟨rfl, (hP σ m).2⟩))
  rwa [Finset.card_image_of_injOn fun p m q m' e => (ht p m).symm.trans ((congrArg τ (funext fun i => congrFun e (.inl i))).trans
    (ht q m')), ← approximation_growth_bounds.unfolding_x] at this
omit h_degree_bound_3 matrix_to_complex

theorem combine_hypotheses (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (m_divisible_by_three : pade_approximation_main) (le_H_plus_one_times_pi : gram_matrix_determinant) (action_preserves_subspace_and_rank : axiom_equivariance) : product_bound_implication := fun h_degree_bound_3 matrix_to_complex g M b₀ b₁ b N 𝔥 σ G t h0 h1 monomial_inverse_map ad bounded_of_succ hN U F P hF hP => by
  classical
  have good_dim : ∀ x, x ∈ h_omega_set 𝔥 ↔ good_sequence_properties 𝔥 x := fun x => ⟨fun ⟨u, _, v, w⟩ => ⟨u, ad.2.1, (((l1 g).1 x u).2.2.2.2 _).1 w ▸ v⟩,
    fun u => ⟨u.1, _, u.2.2, (((l1 g).1 x u.1).2.2.2.2 _).2 rfl⟩⟩
  have M0 : 0 < 8 * M ^ 2 := by have := G.to_nat_primrec; positivity
  choose π ζ integer_matrix_one _ total_scale using G.base.mono
  replace total_scale : ∀ γ : multiplicative_submultiplicative g, ∀ x ∈ symm_implies g, ∃ s : ℂ, s ≠ 0 ∧ (fun i => (ζ γ i)⁻¹ * rational_theta_series M (multiplicative_action_instance γ.1 x) (π γ i)) = s • rational_theta_series M x := fun γ x m =>
    let ⟨s, u, w⟩ := total_scale γ x m
    ⟨s, fun e => pow_ne_zero _ (((choice_q_H_pi_bound g).2.1 γ).2 x m).1 (by rw [← u, e, zero_pow (by omega)]), funext fun i => by
      rw [w, mul_comm s, mul_assoc, inv_mul_cancel_left₀ fun e => zero_ne_one (α := ℂ) (by rw [← integer_matrix_one γ i, e, zero_pow M0.ne'])]
      rfl⟩
  choose! γ 𝔨 v matrix_right_inverse matrix_left_inverse unit_shift_lemma pair_four_eq_neg_2 K_difference_in_span using fun x (m : x ∈ P) => show ∃ (γ : multiplicative_submultiplicative g) (𝔨 : Lie g) (v : indexed_function g ℤ), reduced_triangular_form_membership (multiplicative_action_instance γ.1 x) ∧
      (∀ p q, |(v p q : ℝ)| ≤ b * N ^ 2) ∧ (∀ Y, primrec_fst_of_tuple (v.map (Int.cast : ℤ → ℝ)) Y = (N : ℝ) • Y ↔ Y ∈ real_span_lie 𝔨) ∧ cast_to_complex (multiplicative_action_instance γ.1 x) ∈ real_span_lie 𝔨 ∧
        multiplicative_action_instance γ.1 '' shifted_set 𝔥 x = shifted_set 𝔨 (multiplicative_action_instance γ.1 x) by
    have a := (good_dim x).1 (hP x m).1
    obtain ⟨γ, r⟩ := G.red.1 x a.1
    obtain ⟨u, -, w⟩ := action_preserves_subspace_and_rank g _ ((choice_q_H_pi_bound g).2.1 γ).1
    obtain ⟨𝔨, c⟩ := u 𝔥
    obtain ⟨-, w_of_EE_identity, w_of_WEx_identity⟩ := w _ _ c
    obtain ⟨n, -, n1, shift_two, -⟩ := w_of_WEx_identity x a.1
    rw [← funext ((choice_q_H_pi_bound g).1 γ.1)] at n n1 shift_two
    replace n := n ⟨a.1, a.2.1, fun A u => ((m_divisible_by_three g).2.2 𝔥).2.2.1 _ a.2.2 _ ((((m_divisible_by_three g).2.2 𝔥).2.1 A).2 u)⟩
    obtain ⟨v, v1, v2⟩ := monomial_inverse_map 𝔨 _ N (G.red.2.1 _ r) n (w_of_EE_identity γ rfl N bounded_of_succ)
    obtain ⟨e1, e2, -⟩ := (le_H_plus_one_times_pi g 𝔨 _ n).2.2.2.2.2 N v ⟨bounded_of_succ.1, v2⟩
    exact ⟨γ, 𝔨, v, r, v1, fun Y => ⟨fun e => ((real_span_lie 𝔨).smul_mem_iff (Nat.cast_pos.2 bounded_of_succ.1).ne').1 (e ▸ e1 Y), e2 Y⟩, (n1 a).2.2, shift_two⟩
  have g_at_base := G.g_le_b.trans h0
  have a : ∀ {n j}, n ≤ b → Le j b n := Le.le_of_le_R
  have abs_le_one_cases : Le 4 b (2 * (1 + b + 2 * (b * b))) :=
    Le.mul Le.rational_num_bound ((Le.add (j := 1) Le.rational_num_bound (a le_rfl)).add (Le.mul Le.rational_num_bound (Le.mul (j := 0) (a le_rfl) (a le_rfl))))
  have main_result_step_three : Le (25 + 4) b (approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 25 (2 * (1 + b + 2 * (b * b)))) := fun B => (approximation_growth_bounds.mono_right_2 25 (abs_le_one_cases B)).trans (approximation_growth_bounds.polynomial_ring_hom_composition 25 4 b).le
  have ch := p_adic_lift_bound h_degree_bound_3 matrix_to_complex l1 t h1 g_at_base
  generalize approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness 25 (2 * (1 + b + 2 * (b * b))) = Δ at main_result_step_three ch
  refine (zmod_char_group_homomorphism (n := Δ) ((Fintype.piFinset fun _ => Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)) ×ˢ Finset.univ ×ˢ
      Fintype.piFinset fun _ => (Polynomial.nthRoots (8 * M ^ 2) (1 : ℂ)).toFinset)
    (fun x => (fun p : _ × _ => v x p.1 p.2, ⇑(π (γ x)), ζ (γ x))) (fun x m => Finset.mem_product.2
      ⟨Fintype.mem_piFinset.2 fun p => Finset.mem_Icc.2 (abs_le.1 ?_), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun i => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots M0).2 (integer_matrix_one _ i))⟩⟩) fun Q hQ hQ' => ?_).trans ?_
  · have := (matrix_left_inverse x m p.1 p.2).trans (show (b : ℝ) * N ^ 2 ≤ b * b ^ 2 by gcongr)
    exact_mod_cast this
  · obtain rfl | ⟨x₀, m₀⟩ := Q.eq_empty_or_nonempty
    · exact Nat.zero_le _
    have q : ∀ x ∈ Q, x ∈ P ∧ v x = v x₀ ∧ ⇑(π (γ x)) = π (γ x₀) ∧ ζ (γ x) = ζ (γ x₀) := fun x m => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hQ' x m x₀ m₀)
      exact ⟨hQ m, Matrix.ext fun i j => congrFun e1 (i, j), Prod.mk.inj e2⟩
    have power_p_minus_one_in_closure := fun x m => total_scale (γ x) x (hP x (q x m).1).1.1
    have p₀ := (q x₀ m₀).1
    have : Countable (matrix_over g ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have := ch ((v x₀).map Int.cast) N (U.comap (LinearMap.pi fun i => (ζ (γ x₀) i)⁻¹ • LinearMap.proj (π (γ x₀) i)))
      ((Set.countable_range fun p : multiplicative_submultiplicative g × F => multiplicative_action_instance (γ x₀).1 (multiplicative_action_instance p.1.1 p.2.1)).mono fun τ ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ => by
        obtain ⟨x, w, rfl⟩ := (K_difference_in_span x₀ p₀).ge ⟨u1, sub_mem ((unit_shift_lemma x₀ p₀ _).1 double_submodule_via_product) (pair_four_eq_neg_2 x₀ p₀)⟩
        obtain ⟨s, s0, e⟩ := total_scale (γ x₀) x w.1
        obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := hF x ((good_dim x).2 ⟨w.1, ad.2.1, by simpa using add_mem w.2 ((good_dim _).1 (hP _ p₀).1).2.2⟩)
          ((U.smul_mem_iff s0).1 (e.subst (motive := (· ∈ U)) triple_product_of_t_minus_one_is_zero))
        obtain ⟨δ, -, rfl⟩ := G.base.sep y y2.1 x w.1 h_zero_set_cover
        exact ⟨(δ, ⟨y, one_le_y_x⟩), rfl⟩) (Q.image fun x => multiplicative_action_instance (γ x).1 x) (Finset.forall_mem_image.2 fun x m => by
        obtain ⟨u, e1, e2, g_inverse_lipschitz⟩ := q x m
        obtain ⟨s, -, e⟩ := power_p_minus_one_in_closure x m
        rw [← e1, ← e2, ← g_inverse_lipschitz]
        exact ⟨matrix_right_inverse x u, (unit_shift_lemma x u _).2 (pair_four_eq_neg_2 x u), e.symm.subst (motive := (· ∈ U)) (U.smul_mem s (hP x u).2.1)⟩)
    rwa [Finset.card_image_of_injOn fun x m x' m' e => (hP x (q x m).1).2.2 x' (q x' m').1 (by
      obtain ⟨⟨s, s0, u⟩, s', s1, u'⟩ := And.intro (power_p_minus_one_in_closure x m) (power_p_minus_one_in_closure x' m')
      rw [(q x m).2.2.1, (q x m).2.2.2, show multiplicative_action_instance (γ x).1 x = _ from e] at u
      rw [(q x' m').2.2.1, (q x' m').2.2.2, u] at u'
      exact ⟨s'⁻¹ * s, mul_ne_zero (inv_ne_zero s1) s0, by rw [mul_smul, u', inv_smul_smul₀ s1]⟩)] at this
  have c0 : Fintype.card (separating_model_data g M) ≤ b := by simpa [two_mul] using G.le.2.trans h0
  have c1 : Le 1 b (Fintype.card (fin_g_coproduct g)) := ((a g_at_base).add (a g_at_base)).Le_antitone (by simp)
  have c2 : Le 3 b (b * b ^ 2) := (a le_rfl).mul (Le.pow (j := 0) (a le_rfl) Le.rational_num_bound)
  rw [Finset.card_product, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_prod,
    show (Finset.Icc (-(b * b ^ 2 : ℕ) : ℤ) (b * b ^ 2 : ℕ)).card = b * b ^ 2 + b * b ^ 2 + 1 by rw [Int.card_Icc]; omega]
  refine approximation_growth_bounds.up (approximation_growth_bounds.le_one_of_le_enum (G.tower_one_lower_bound.mono h0) (Le.mono (j := 25 + 4 + 1) (Le.mul main_result_step_three
    (Le.mono (j := 8) (Le.mul (((c2.add c2).add Le.rational_num_bound).pow ((c1.mul c1).mul (c1.mul c1)).mono) (Le.mul ((a c0).pow (a c0))
      (Le.pow (j := 4) ?_ (a c0))))))))
  exact (Le.mul Le.rational_num_bound (Le.pow (j := 1) (a (G.le.1.trans h0)) Le.rational_num_bound)).Le_antitone
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

end fast_growing_bounds_algebraic.B.submodule_fiber_cardinality_bounds
