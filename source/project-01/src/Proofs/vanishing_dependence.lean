import Proofs.homogeneous_poly_bidegree
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial hiding funext
open Module height_comparison_framework
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
noncomputable section
variable {L I : Type} [Field L]

def grid_or_option_type (ψ : (Fin 2 → L) → Fin 2 → L) (s : Fin 2 → L) : Prop := ∃ (G : MvPolynomial (Fin 2) L) (e : ℕ) (k : ℕ → ℕ),
  G.IsHomogeneous e ∧ G ≠ 0 ∧ StrictMono k ∧ ∀ i, eval (ψ^[k i] s) G = 0
def is_integer_matrix_integer_matrix_properties (R : Finset I) (P : I → MvPolynomial zero_counting_open_domain L) (y : Fin 3 → L) (s : Fin 2 → L) : Prop :=
  ∀ i ∈ R, eval (Sum.elim y s) (P i) = 0

theorem bounded_linear_dependence (pp : diophantine_height_inequalities.special_torsion_cardinality) {d : ℕ} (d2 : 2 ≤ d) : ∃ B k : ℕ, ∀ (E : Type) [Field E] [NumberField E]
    (τ : E →+* dual_algebraic_closure_Q) (ψ : Fin 2 → MvPolynomial (Fin 2) dual_algebraic_closure_Q), (∀ i, (ψ i).IsHomogeneous d) →
    (∀ s, (∀ i, eval s (ψ i) = 0) → s = 0) → (∀ i α, ∃ a, τ a = (ψ i).coeff α) → ∃ T : Finset (Fin 2 → dual_algebraic_closure_Q),
      T.card ≤ B * finrank ℚ E ^ k + 1 ∧ (∀ c ∈ T, c ≠ 0) ∧ ∀ s, (∀ i, ∃ a, τ a = s i) →
        grid_or_option_type (fun s i => eval s (ψ i)) s → ∃ c ∈ T, ∑ i, c i * s i = 0 := by
  obtain ⟨B, k, pp⟩ : ∃ B k : ℕ, ∀ (E : Type) [Field E] [NumberField E] (r : coprime_homogeneous_pair E d) (T : Finset (Option E)),
    (∀ x ∈ T, is_periodic_point_height_comparison_framework r x) → T.card ≤ B * finrank ℚ E ^ k := ⟨_, _, pp d d2⟩
  refine ⟨B, k, fun E _ _ τ ψ hom nz mem => ?_⟩
  classical
  choose h_iso_2 e0 using fun i => (mem_range_map_iff_coeffs_subset (f := τ) (x := ψ i)).2 fun a q => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    exact mem i α
  obtain rfl : (fun i => map τ (h_iso_2 i)) = ψ := funext e0
  let g : homogeneous_injective_system E 1 d := ⟨h_iso_2, fun i => (hom i).of_map τ.injective, fun y w => funext fun i => by
    let _ := τ.toAlgebra
    let ρ : AlgebraicClosure E →ₐ[E] dual_algebraic_closure_Q := IsAlgClosed.lift
    refine (map_eq_zero ρ).1 (congrFun (nz (fun i => ρ (y i)) fun i => (eval_map _ _ _).trans ?_) i)
    exact (comp_aeval_apply y ρ _).symm.trans ((congrArg ρ (w i)).trans (map_zero ρ))⟩
  obtain ⟨r, addition_is_invariant⟩ : ∃ r : coprime_homogeneous_pair E d, r.H_det_one = g.H_det_one := ⟨⟨h_iso_2 0, h_iso_2 1, g.hom 0, g.hom 1, fun v ratio_le_sum_cross => by
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact ratio_le_sum_cross (g.lie_module_property v (Fin.forall_fin_two.2 h))⟩, funext fun v => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)⟩
  have fin : {x | is_periodic_point_height_comparison_framework r x}.Finite := by
    by_contra inf
    obtain ⟨T, a, b⟩ := Set.Infinite.exists_subset_card_eq inf (B * finrank ℚ E ^ k + 1)
    have := pp E r T fun x hx => a hx
    omega
  refine ⟨insert ![1, 0] (fin.toFinset.image fun x => ![τ (option_to_vector x 1), -τ (option_to_vector x 0)]),
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans
      (pp E r _ fun x hx => fin.mem_toFinset.1 hx))), fun c hc => ?_, fun s hs ⟨G, e, k, hG, germ_at_zero, mono, z⟩ => ?_⟩
  · rcases Finset.mem_insert.1 hc with rfl | hc
    · simp
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hc
      cases x <;> simp [option_to_vector]
  choose s₀ e1 using hs
  obtain rfl : τ ∘ s₀ = s := funext e1
  rcases eq_or_ne s₀ 0 with rfl | s0
  · exact ⟨_, Finset.mem_insert_self _ _, by simp⟩
  obtain ⟨x, a, a0, rfl⟩ := nonzero_vector_scalar_multiple s0
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 (?_ : is_periodic_point_height_comparison_framework r x))), by
    simp [Fin.sum_univ_two]; ring⟩
  choose p c c0 hp using fun n => nonzero_vector_scalar_multiple ((g.subexponential_growth_iterate n).eval_map_nonzero (right_ne_zero_of_smul s0))
  obtain ⟨i, j, lt, q⟩ := (finite_zero_set_homogeneous τ hG germ_at_zero).exists_lt_map_eq_of_forall_mem (f := fun i => p (k i)) fun i => by
    have := (congrArg (fun v : Fin 2 → dual_algebraic_closure_Q => eval v G) ((iterate_map_ring_hom g τ (k i) (a • option_to_vector x)).trans
      ((congrArg (τ ∘ ·) ((g.iterate_morphism_eval _ _).symm.trans (((g.subexponential_growth_iterate _).eval_pair_smul _ _).trans
        ((congrArg _ (hp _)).trans (smul_smul _ _ _))))).trans (ring_hom_commutes_smul τ _ _)))).symm.trans (z i)
    exact (mul_eq_zero.1 ((eval_smul_homogeneous_height_chain_conjectures hG _ _).symm.trans this)).resolve_left
      (pow_ne_zero _ ((map_ne_zero τ).2 (mul_ne_zero (pow_ne_zero _ a0) (c0 _))))
  refine ⟨k i, k j, mono lt, c (k j) / c (k i), div_ne_zero (c0 _) (c0 _), ?_⟩
  have w : ∀ n, r.H_det_one^[n] (option_to_vector x) = c n • option_to_vector (p n) := fun n => by
    rw [addition_is_invariant]; exact (g.iterate_morphism_eval _ _).symm.trans (hp n)
  rw [w, w, show p (k i) = p (k j) from q, smul_smul, div_mul_cancel₀ _ (c0 _)]

theorem dichotomy_vanishing_or_dependence {δ m N b l : ℕ} (F : homogeneous_injective_system L 2 δ) {ι : Fin 3 → hermitian_complex_structure L 1} (hι : ∀ i, (ι i).IsHomogeneous m)
    {Y : Set (finsupp_zmod_p L 1)} (gen : field_data N Y) (integral_operator_analytic : 0 < l)
    (pre : ∀ t ∈ Y, scaled_y0 ι t ≠ 0 ∧ ∃ (a p : ℕ) (c : L), 0 < p ∧ F.H_det_one^[a + p] (scaled_y0 ι t) = c • F.H_det_one^[a] (scaled_y0 ι t))
    {R : Finset I} {P : I → MvPolynomial zero_counting_open_domain L} (hP : ∀ i ∈ R, ∃ e : ℕ × ℕ, e.1 ≤ b ∧ weighted_homogeneous_approximation_germ_main (P i) e)
    {ψ : (Fin 2 → L) → Fin 2 → L} (fwd : ∀ y s, is_integer_matrix_integer_matrix_properties R P y s → is_integer_matrix_integer_matrix_properties R P (F.H_det_one^[l] y) (ψ s))
    (base : ∀ y s, (∀ s, is_integer_matrix_integer_matrix_properties R P (F.H_det_one^[l] y) s) → is_integer_matrix_integer_matrix_properties R P y s) {A : Fin 2 → MvPolynomial zero_counting_open_domain L} {e : ℕ × ℕ}
    (hA : ∀ i, weighted_homogeneous_approximation_germ_main (A i) e) {T : Finset (Fin 2 → L)} (spec_condition_a : ∀ c ∈ T, c ≠ 0)
    (hT : ∀ t ∈ Y, (is_integer_matrix_integer_matrix_properties R P (scaled_y0 ι t) fun i => eval (Sum.elim (scaled_y0 ι t) t) (A i)) ∧
      ((grid_or_option_type ψ fun i => eval (Sum.elim (scaled_y0 ι t) t) (A i)) → ∃ c ∈ T, ∑ i, c i * eval (Sum.elim (scaled_y0 ι t) t) (A i) = 0))
    (sigma_tendsto_at_top : b * m + T.card * (e.1 * m + e.2) ≤ N) : (∀ t s, is_integer_matrix_integer_matrix_properties R P (scaled_y0 ι t) s) ∨
      ∃ c : Fin 2 → L, c ≠ 0 ∧ ∀ t : Fin 2 → L, ∑ i, c i * eval (Sum.elim (scaled_y0 ι t) t) (A i) = 0 := by
  by_contra h
  simp only [is_integer_matrix_integer_matrix_properties] at h
  push Not at h
  obtain ⟨⟨t₀, s₀, i₀, r₀, n₀⟩, h⟩ := h
  obtain ⟨e₀, le, h₀⟩ := hP i₀ r₀
  obtain ⟨G, hG, a1⟩ : ∃ G : embedding_data_multivariate_system_framework L 1, G.IsHomogeneous (e₀.1 * m + e₀.2 * 0) ∧
      ∀ t, eval t G = eval (Sum.elim (scaled_y0 ι t) s₀) (P i₀) :=
    ⟨_, h₀.G_bind hι fun i => isHomogeneous_C _ (s₀ i), fun t => by simp only [eval_bind1_sum_elim, eval_C]; rfl⟩
  obtain ⟨H, hH, a2⟩ : ∃ H : (Fin 2 → L) → embedding_data_multivariate_system_framework L 1, (∀ c, (H c).IsHomogeneous (e.1 * m + e.2 * 1)) ∧
      ∀ t c, eval t (H c) = ∑ i, c i * eval (Sum.elim (scaled_y0 ι t) t) (A i) :=
    ⟨fun c => ∑ i, C (c i) * bind₁ (Sum.elim ι X) (A i), fun c => IsHomogeneous.sum _ _ _ fun i _ =>
      ((hA i).G_bind hι (isHomogeneous_X L)).C_mul _, fun t c => by
        simp only [map_sum, map_mul, eval_C]
        exact Finset.sum_congr rfl fun i _ => congrArg _ ((eval_bind1_sum_elim ι _ _ t).trans
          (congrArg (fun s : Fin 2 → L => eval (Sum.elim (scaled_y0 ι t) s) (A i)) (funext fun _ => eval_X _)))⟩
  refine mul_ne_zero (fun z => n₀ (by rw [← a1, z, map_zero])) (Finset.prod_ne_zero_iff.2 fun c hc z =>
    (h c (spec_condition_a c hc)).elim fun t q => q (by rw [← a2, z, map_zero])) (spanning_set_iff_vanishing.1 gen (G * ∏ c ∈ T, H c) _
      (hG.mul (IsHomogeneous.prod T H _ fun c _ => hH c)) ?_ fun t ht => ?_)
  · rw [Finset.sum_const, smul_eq_mul, mul_zero, add_zero, mul_one]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _).trans sigma_tendsto_at_top
  rw [map_mul, a1, map_prod, mul_eq_zero, or_iff_not_imp_left]
  intro nb
  refine ((hT t ht).2 ?_).elim fun c z => Finset.prod_eq_zero z.1 ((a2 _ _).trans z.2)
  obtain ⟨residual_vector, a, p, c, p0, affine_transform⟩ := pre t ht
  have on := (hT t ht).1
  generalize (fun i => eval (Sum.elim (scaled_y0 ι t) t) (A i)) = s at on ⊢
  generalize scaled_y0 ι t = y at on residual_vector affine_transform nb
  have f1 : ∀ k, is_integer_matrix_integer_matrix_properties R P (F.H_det_one^[l * k] y) (ψ^[k] s) := fun k => by
    induction k with
    | zero => exact on
    | succ k ih =>
      rw [Function.iterate_succ_apply', mul_add_one, add_comm, Function.iterate_add_apply]
      exact fwd _ _ ih
  have f2 : ∀ k, ¬ ∀ s, is_integer_matrix_integer_matrix_properties R P (F.H_det_one^[l * k] y) s := fun k => by
    induction k with
    | zero => exact fun q => nb (q s₀ i₀ r₀)
    | succ k ih =>
      rw [mul_add_one, add_comm, Function.iterate_add_apply]
      exact fun q => ih fun s => base _ s q
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left a integral_operator_analytic)
  have pair_three_eq_not := f2 a
  simp only [is_integer_matrix_integer_matrix_properties, hi] at pair_three_eq_not
  push Not at pair_three_eq_not
  obtain ⟨s₁, i₁, r₁, n₁⟩ := pair_three_eq_not
  obtain ⟨e₁, -, h₁⟩ := hP i₁ r₁
  have a3 : ∀ s : Fin 2 → L, eval s (bind₁ (Sum.elim (fun j => C (F.H_det_one^[a + i] y j)) X) (P i₁)) =
      eval (Sum.elim (F.H_det_one^[a + i] y) s) (P i₁) := fun s => (eval_bind1_sum_elim _ _ _ s).trans
    (congrArg₂ (fun (u : Fin 3 → L) (v : Fin 2 → L) => eval (Sum.elim u v) (P i₁)) (funext fun _ => eval_C _)
      (funext fun _ => eval_X _))
  refine ⟨_, _, fun k => a + k * p, h₁.G_bind (fun j => isHomogeneous_C _ (F.H_det_one^[a + i] y j)) (isHomogeneous_X L),
    fun z => n₁ ((a3 _).symm.trans (by rw [z, map_zero])),
    fun _ _ lt => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right lt p0) _, fun k => (a3 _).trans ?_⟩
  obtain ⟨c', q⟩ := iterate_scalar_periodicity F affine_transform i (l * k)
  have w := f1 (a + k * p) i₁ r₁
  rw [mul_add, hi, ← mul_assoc, q] at w
  exact (mul_eq_zero.1 ((h₁.smul _ _ _).symm.trans w)).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul
    (((F.iterate_morphism_eval _ _).symm.trans_ne ((F.subexponential_growth_iterate _).eval_map_nonzero residual_vector)) ∘ q.trans)))

end
end height_chain_conjectures.approximation_germ_main
