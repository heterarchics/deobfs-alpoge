import Proofs.place_log_height_bound

noncomputable section

open NumberField Height Real Module derivation_frame_existence derivation_frame_existence.primcodable_structure.place_log_height_bound IntermediateField

namespace ideal_saturation_main_theorems.D.height_jacobian_specialization

section
variable {K : Type} [Field K] [NumberField K] {c m p q M M₀ : ℕ} {τ : Fin (q + 1) → K} {u : Fin c → Fin p → K}
  {J : Fin c → K} {f : K}

theorem implies_loc (M0 : 0 < M) (exp_half_product : 0 < M₀) (pair_zero_eq_eq : f ≠ 0) (t0 : ∀ a, τ a ≠ 0) (eisenstein_lambert_series : ∀ j, J j ≠ 0) (w : FinitePlace K)
    (hf : ∃ j, ∀ a, w (M₀ * (f * τ a)) ≤ w (J j) ^ m)
    (hg : w (M : K) = 1 → w (M₀ : K) = 1 → ∃ (j : _) (ξ : K), (w ξ < 1 ∨ ξ = 1 ∧ ∀ i, w (u j i) = 1) ∧
      ∀ a, w (f * τ a) ≤ w (J j * ξ) ^ m) :
    ∃ j, ∃ t : ℝ, (t = valuation_subring_not_mem_iff w ∨ t = 0 ∧ ∀ i, w (u j i) = 1) ∧ ∀ a,
      log (w (f * τ a)) ≤ m * (log (w (J j)) - t) - (m + 1) * log (w ((M * M₀ : ℕ) : K)) := by
  have index_three : (M₀ : K) ≠ 0 := Nat.cast_ne_zero.2 exp_half_product.ne'
  have theta_nonvanishing_bound : ((M * M₀ : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos M0 exp_half_product).ne'
  have mu : w ((M * M₀ : ℕ) : K) = w (M : K) * w (M₀ : K) := by rw [Nat.cast_mul, map_mul]
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have l1 : w ((M * M₀ : ℕ) : K) ≤ w (M₀ : K) := mu ▸ mul_le_of_le_one_left (apply_nonneg w _) (rational_integer_val_bound w M)
  have substitution_hom : ∀ {y : K}, y ≠ 0 → 0 < w y := fun h => FinitePlace.pos_iff.2 h
  have amf_construction : ∀ a, 0 < w (f * τ a) := fun a => substitution_hom (mul_ne_zero pair_zero_eq_eq (t0 a))
  obtain l | e := (rational_integer_val_bound w (M * M₀)).lt_or_eq
  · obtain ⟨j, k⟩ := hf
    refine ⟨j, valuation_subring_not_mem_iff w, .inl rfl, fun a => ?_⟩
    have r := log_le_log (substitution_hom (mul_ne_zero index_three (mul_ne_zero pair_zero_eq_eq (t0 a)))) (k a)
    rw [map_mul, log_mul (substitution_hom index_three).ne' (amf_construction a).ne', log_pow] at r
    nlinarith [field_sum_sq_bound w theta_nonvanishing_bound l, log_le_log (substitution_hom theta_nonvanishing_bound) l1]
  · have e1 : w (M₀ : K) = 1 := le_antisymm (rational_integer_val_bound w _) (e ▸ l1)
    obtain ⟨j, ξ, k, r⟩ := hg (by rwa [mu, e1, mul_one] at e) e1
    rw [e, log_one, mul_zero]
    obtain l | ⟨rfl, k⟩ := k
    · refine ⟨j, valuation_subring_not_mem_iff w, .inl rfl, fun a => ?_⟩
      have x1 : w ξ ≤ exp (-valuation_subring_not_mem_iff w) := by
        by_cases x0 : ξ = 0
        · rw [x0, map_zero]
          exact (exp_pos _).le
        · exact (log_le_iff_le_exp (substitution_hom x0)).1 (field_sum_sq_bound w x0 l)
      have r1 : w (J j * ξ) ^ m ≤ (w (J j) * exp (-valuation_subring_not_mem_iff w)) ^ m := by
        rw [map_mul]
        exact pow_le_pow_left₀ (mul_nonneg (apply_nonneg w _) (apply_nonneg w _))
          (mul_le_mul_of_nonneg_left x1 (apply_nonneg w _)) m
      have r2 := log_le_log (amf_construction a) ((r a).trans r1)
      rw [log_pow, log_mul (substitution_hom (eisenstein_lambert_series j)).ne' (exp_pos _).ne', log_exp] at r2
      linarith
    · refine ⟨j, 0, .inr ⟨rfl, k⟩, fun a => ?_⟩
      have r2 := log_le_log (amf_construction a) (r a)
      rw [log_pow, mul_one] at r2
      linarith

theorem quadratic_integral_bound (M0 : 0 < M) (exp_half_product : 0 < M₀) (pair_zero_eq_eq : f ≠ 0) (t0 : ∀ a, τ a ≠ 0) (eisenstein_lambert_series : ∀ j, J j ≠ 0) (u0 : ∀ j i, u j i ≠ 0)
    (hi : ∀ w : InfinitePlace K, ∃ j, ∀ a, w (f * τ a) ≤ M₀ * w (J j) ^ m)
    (hf : ∀ w : FinitePlace K, ∃ j, ∀ a, w (M₀ * (f * τ a)) ≤ w (J j) ^ m)
    (hg : ∀ w : FinitePlace K, w (M : K) = 1 → w (M₀ : K) = 1 → ∃ (j : _) (ξ : K),
      (w ξ < 1 ∨ ξ = 1 ∧ ∀ i, w (u j i) = 1) ∧ ∀ a, w (f * τ a) ≤ w (J j * ξ) ^ m) :
    ∃ (a : InfinitePlace K → Fin c) (b : FinitePlace K → Fin c) (t : FinitePlace K → ℝ) (s : Finset (FinitePlace K)),
      (∀ w, t w = valuation_subring_not_mem_iff w ∨ t w = 0 ∧ ∀ i, w (u (b w) i) = 1) ∧ (∀ w ∉ s, ∀ j, w (J j) = 1 ∧ ∀ i, w (u j i) = 1) ∧
      logHeight τ ≤ m * (∑ w : InfinitePlace K, w.mult * log (w (J (a w))) + ∑ w ∈ s, (log (w (J (b w))) - t w)) +
        finrank ℚ K * (log M₀ + (m + 1) * (log M + log M₀)) := by
  classical
  choose a ha using hi
  choose b t ht hb using fun w => implies_loc M0 exp_half_product pair_zero_eq_eq t0 eisenstein_lambert_series w (hf w) (hg w)
  have theta_nonvanishing_bound : 0 < M * M₀ := Nat.mul_pos M0 exp_half_product
  have poly_q : (0 : ℝ) < M₀ := Nat.cast_pos.2 exp_half_product
  obtain ⟨s₁, h₁⟩ := val_top_determinant_bound (fun i => f * τ i) fun i => mul_ne_zero pair_zero_eq_eq (t0 i)
  obtain ⟨s₂, h₂⟩ := val_top_determinant_bound J eisenstein_lambert_series
  obtain ⟨s₃, h₃⟩ := val_top_determinant_bound (fun q : Fin c × Fin p => u q.1 q.2) fun q => u0 q.1 q.2
  obtain ⟨s₄, h₄⟩ := val_top_determinant_bound (fun _ : Unit => ((M * M₀ : ℕ) : K)) fun _ => Nat.cast_ne_zero.2 theta_nonvanishing_bound.ne'
  have k := admissible_D_bound (fun i => f * τ i) (fun i => mul_ne_zero pair_zero_eq_eq (t0 i)) (fun w => m * log (w (J (a w))) + log M₀) _
    (s₁ ∪ s₂ ∪ s₃ ∪ s₄) (fun w q => h₁ w fun e => q (by simp [e])) (fun w i => by
      have r := log_le_log (InfinitePlace.pos_iff.2 (mul_ne_zero pair_zero_eq_eq (t0 i))) (ha w i)
      rw [log_mul poly_q.ne' (pow_pos (InfinitePlace.pos_iff.2 (eisenstein_lambert_series _)) _).ne', log_pow] at r
      linarith) hb
  have e : logHeight (fun i => f * τ i) = logHeight τ := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_smul_eq_mulHeight τ pair_zero_eq_eq]
    rfl
  have sl := sum_log_rational_integer_places theta_nonvanishing_bound (s₁ ∪ s₂ ∪ s₃ ∪ s₄) fun w q => h₄ w (fun e => q (by simp [e])) ()
  refine ⟨a, b, t, s₁ ∪ s₂ ∪ s₃ ∪ s₄, ht, fun w q j => ⟨h₂ w (fun e => q (by simp [e])) j,
    fun i => h₃ w (fun e => q (by simp [e])) (j, i)⟩, ?_⟩
  rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sl, Nat.cast_mul M,
    log_mul (Nat.cast_pos.2 M0).ne' poly_q.ne'] at k
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (m : ℝ), ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at k
  linarith

theorem coeff_in_W_of_sum_mem (h : τ 0 = 1) (a : Fin (q + 1)) : logHeight₁ (τ a) ≤ logHeight τ := by
  have := logHeight_comp_le ![a, 0] τ
  rwa [show τ ∘ ![a, 0] = ![τ a, 1] from funext (Fin.forall_fin_two.2 ⟨rfl, h⟩), ← logHeight₁_eq_logHeight] at this

theorem safe_pair_index (F : Type) [Field F] [NumberField F] : 0 ≤ log |(discr F : ℝ)| :=
  log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

end

theorem le_of_le_default {h S C C' L l l₀ r r₀ m : ℝ} (a : h ≤ m * S + r * (l₀ + (m + 1) * (l + l₀)))
    (b : S ≤ 1 / (2 * (m + 1)) * h + C * (1 + L)) (c : |C| ≤ C') (h0 : 0 ≤ h) (rr : r ≤ r₀) (poly_f : 0 ≤ r) (m0 : 0 ≤ m)
    (h_zero_smul : 0 ≤ L) (integral_operator_analytic : 0 ≤ l) (l1 : 0 ≤ l₀) : h ≤ 2 * (m * C' + r₀ * (m + 2) * (1 + l₀)) * (1 + l + L) := by
  have C0 : 0 ≤ C' := (abs_nonneg C).trans c
  have C1 : C * (1 + L) ≤ C' * (1 + l + L) :=
    mul_le_mul ((le_abs_self C).trans c) (by linarith) (by linarith) C0
  have e : m * (1 / (2 * (m + 1)) * h) ≤ h / 2 := by
    rw [← mul_assoc, mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) two_pos]
    nlinarith
  have d : r * (l₀ + (m + 1) * (l + l₀)) ≤ r₀ * ((m + 2) * ((1 + l₀) * (1 + l + L))) := by
    refine mul_le_mul rr ?_ (by positivity) (poly_f.trans rr)
    have : l + l₀ ≤ (1 + l₀) * (1 + l + L) := by nlinarith [mul_nonneg l1 integral_operator_analytic, mul_nonneg l1 h_zero_smul]
    nlinarith [mul_le_mul_of_nonneg_left this m0]
  nlinarith [mul_le_mul_of_nonneg_left b m0, mul_le_mul_of_nonneg_left C1 m0]

variable {E K F : Type} [Field E] [CharZero E] [Field K] [CharZero K] [Field F] {p : ℕ}

theorem sub_2 (τ : Fin p → E) : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (j : K →+* E) (t : Fin p → K), τ = j ∘ t ∧
    ∀ y, y ∈ adjoin ℚ (Set.range τ) ↔ ∃ z, j z = y :=
  ⟨(adjoin ℚ (Set.range τ)).toSubfield, inferInstance, inferInstance, (adjoin ℚ (Set.range τ)).toSubfield.subtype,
    fun a => ⟨τ a, subset_adjoin ℚ _ ⟨a, rfl⟩⟩, rfl, fun y => ⟨fun h => ⟨⟨y, h⟩, rfl⟩, fun ⟨z, h⟩ => h ▸ z.2⟩⟩

theorem lift_to_extended_index (fourier_transform_sum_a_identity : derivation_axioms) (j : K →+* E) (t : Fin p → K) (ind : AlgebraicIndependent ℚ (j ∘ t))
    (h : ∀ y, j y ∈ adjoin ℚ (Set.range (j ∘ t))) : adjoin ℚ (Set.range (one_2 t)) = ⊤ ∧
      ∃ (d : Basis (Fin p) K (Derivation ℚ K K)) (δ : Fin p → Derivation ℚ E E),
        (∀ a b, δ a ((j ∘ t) b) = if a = b then 1 else 0) ∧ ∀ a y, δ a (j y) = j (d a y) := by
  have prod_type_decidable : ∀ y, y ∈ adjoin ℚ (Set.range t) := fun y => by
    have := h y
    rw [Set.range_comp, show (j : K → E) = j.toRatAlgHom from rfl, ← adjoin_map] at this
    obtain ⟨z, k, e⟩ := this
    exact j.injective e ▸ k
  refine ⟨eq_top_iff.2 fun y _ => adjoin.mono ℚ _ _ (by rintro _ ⟨a, rfl⟩; exact ⟨a.succ, rfl⟩) (prod_type_decidable y), ?_⟩
  obtain ⟨d, du⟩ := (fourier_transform_sum_a_identity ℚ K).2.1 p t (AlgebraicIndependent.of_comp j.toRatAlgHom ind)
  let := j.toAlgebra
  have : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun q => (j.toRatAlgHom.commutes q).symm
  choose δ hδ using fun a => ((fourier_transform_sum_a_identity ℚ E).2.2 K).1 (d a)
  have ap : ∀ (g : Fin p → K) b, (∑ a, g a • d a) (t b) = g b := fun g b => by
    simp [du]
  have li : LinearIndependent K d := Fintype.linearIndependent_iff.2 fun g e b => by rw [← ap g b, e]; rfl
  have sp : ⊤ ≤ Submodule.span K (Set.range d) := fun D _ => (Submodule.mem_span_range_iff_exists_fun K).2
    ⟨fun a => D (t a), sub_eq_zero.1 (Derivation.ext fun y => ((fourier_transform_sum_a_identity ℚ K).1 (Set.range t) y).1
      (isAlgebraic_algebraMap (⟨y, prod_type_decidable y⟩ : adjoin ℚ (Set.range t))) _ (by
        rintro _ ⟨b, rfl⟩
        rw [Derivation.sub_apply, ap, sub_self]))⟩
  refine ⟨Basis.mk li sp, δ, fun a b => (hδ a (t b)).trans ?_, fun a y => by rw [Basis.mk_apply]; exact hδ a y⟩
  rw [du]
  split_ifs
  exacts [map_one _, map_zero _]

omit [CharZero E] [CharZero K] in
theorem to_matrix (j : K →+* E) (d : Fin p → K → K) (δ : Fin p → E → E) (h : ∀ a y, δ a (j y) = j (d a y)) (u : Fin p → K) :
    j (Matrix.of fun i a => d a (u i) / u i).det = (Matrix.of fun a i => δ a (j (u i)) / j (u i)).det := by
  rw [RingHom.map_det, ← Matrix.det_transpose]
  congr 1
  ext a i
  simp [h]

omit [CharZero E] in
theorem mod_index (δ : Fin p → E → E) (u : Fin p → E) (h : (Matrix.of fun a i => δ a (u i) / u i).det ≠ 0) (i : Fin p) :
    u i ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [e])

omit [CharZero E] in
theorem nth_element {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (L : E → Prop) (inv : ∀ y, L y → L y⁻¹) {f : E} {a : α → E}
    {b : β → E} {c : β → γ → E} {T G : Finset E} (hf : L f) (ha : ∀ i, L (a i)) (hb : ∀ i, L (b i)) (hc : ∀ i k, L (c i k))
    (hT : ∀ y ∈ T, L y) (hG : ∀ y ∈ G, L y) : ∃ S : Finset E, (∀ y ∈ S, L y) ∧ (∀ y ∈ S, y⁻¹ ∈ S) ∧ T ⊆ S ∧ G ⊆ S ∧ f ∈ S ∧
      (∀ i, a i ∈ S) ∧ (∀ i, b i ∈ S) ∧ ∀ i k, c i k ∈ S := by
  classical
  have proper_subgroup_existence : (T ∪ G ∪ {f} ∪ Set.range a ∪ Set.range b ∪ Set.range fun q : β × γ => c q.1 q.2 : Set E).Finite :=
    ((((T.finite_toSet.union G.finite_toSet).union (Set.finite_singleton f)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)
  obtain ⟨S, e⟩ := proper_subgroup_existence.exists_finset
  have k : ∀ y ∈ S, L y := fun y h => by
    rcases (e y).1 h with ((((h | h) | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    exacts [hT _ h, hG _ h, hf, ha i, hb i, hc _ _]
  have l : ∀ {y}, _ → y ∈ S ∪ S.image (·⁻¹) := fun h => Finset.mem_union_left _ ((e _).2 h)
  refine ⟨S ∪ S.image (·⁻¹), fun y h => ?_, fun y h => ?_, fun y h => l (.inl (.inl (.inl (.inl (.inl h))))),
    fun y h => l (.inl (.inl (.inl (.inl (.inr h))))), l (.inl (.inl (.inl (.inr rfl)))),
    fun i => l (.inl (.inl (.inr ⟨i, rfl⟩))), fun i => l (.inl (.inr ⟨i, rfl⟩)), fun i k => l (.inr ⟨(i, k), rfl⟩)⟩
  all_goals obtain h | h := Finset.mem_union.1 h
  · exact k y h
  · obtain ⟨z, h', rfl⟩ := Finset.mem_image.1 h
    exact inv z (k z h')
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨z, h', rfl⟩ := Finset.mem_image.1 h
    exact Finset.mem_union_left _ (by rwa [inv_inv])

variable {B : Subalgebra ℚ E} {ev : E → F} {φ : B →+* F}

theorem nz (h : ∀ u : B, ev u = φ u) {y : E} (a : y ∈ B) (b : y⁻¹ ∈ B) (residual_vector : y ≠ 0) : ev y ≠ 0 :=
  (h ⟨y, a⟩).trans_ne (left_ne_zero_of_mul_eq_one (b := φ ⟨y⁻¹, b⟩) (by
    rw [← map_mul, ← map_one φ]
    exact congrArg φ (Subtype.ext (mul_inv_cancel₀ residual_vector))))

omit [CharZero K] in
theorem weighted_pair_construction (h : ∀ u : B, ev u = φ u) (j : K →+* E) : ∃ (A : Subring K) (χ : A →+* F), (∀ y, j y ∈ B → y ∈ A) ∧
    (∀ q : ℚ, (q : K) ∈ A) ∧ ∀ y : A, χ y = ev (j y) :=
  ⟨B.toSubring.comap j, φ.comp (j.restrict _ B fun _ k => k), fun _ k => k, fun q => by
    show j q ∈ B
    rw [map_ratCast]
    exact B.algebraMap_mem q, fun y => (h ⟨j y, y.2⟩).symm⟩

end ideal_saturation_main_theorems.D.height_jacobian_specialization
