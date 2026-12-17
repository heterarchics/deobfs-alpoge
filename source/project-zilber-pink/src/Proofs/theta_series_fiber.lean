import Proofs.axiom_bundle_chains

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem chain_threshold_structure.tower_le_prod {P Q : ℕ → Prop} (h : chain_threshold_structure P) (h' : chain_threshold_structure Q) : chain_threshold_structure fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem chain_threshold_structure.mono {P Q : ℕ → Prop} (h : chain_threshold_structure P) (h' : ∀ M, 0 < M → P M → Q M) : chain_threshold_structure Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem ultrafilter_choice {α : Type} {𝒰 : Ultrafilter ℕ} {P : α → Prop} {Q : ℕ → α → Prop}
    (h : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, P x ∧ Q m x) : ∃ a : ℕ → α, (∀ m, P (a m)) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), Q m (a m) := by
  classical
  obtain ⟨m₀, x₀, h₀, -⟩ := h.exists
  refine ⟨fun m => if h : ∃ x, P x ∧ Q m x then h.choose else x₀, fun m => ?_, h.mono fun m hm => ?_⟩
  · by_cases hm : ∃ x, P x ∧ Q m x
    · simp only [dif_pos hm]; exact hm.choose_spec.1
    · simp only [dif_neg hm]; exact h₀
  · simp only [dif_pos hm]; exact hm.choose_spec.2

theorem hom_preserves_smul {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m.degree = k := by
    by_contra hn
    exact (mem_support_iff.1 hm) (h.coeff_eq_zero hn)
  have e : ∑ i ∈ m.support, m i = k := this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem relation_at_zero {A κ : Type} {θ : A → κ → ℂ} {K : Set ℂ} {f : A → ℂ} (hf : f ∈ F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) {a b : A}
    (h : valid_params_probabilistic_independence_bounds (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  simp only [e, hom_preserves_smul hP, mul_eq_zero, pow_eq_zero_iff', hs, false_and, false_or]
theorem equivalent_theta_same_fiber {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (K : Set ℂ) {a b : A} (h : valid_params_probabilistic_independence_bounds (θ a) (θ b)) :
    F.unit_avoidance_subset X θ K b = F.unit_avoidance_subset X θ K a := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [relation_at_zero hf h]
theorem element_in_own_fiber {A κ : Type} {X : Set A} (θ : A → κ → ℂ) (K : Set ℂ) {a : A} (h : a ∈ X) : a ∈ F.unit_avoidance_subset X θ K a :=
  ⟨h, fun _ _ h => h⟩
theorem fiber_is_in_equivalence_class {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (K : Set ℂ) (a : A) :
    F.ring_like_structure_on_relation X (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) (F.unit_avoidance_subset X θ K a) :=
  ⟨{f ∈ F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K | f a = 0}, fun _ h => h.1, by
    ext t; exact and_congr_right fun _ => ⟨fun h f hf => h f hf.1 hf.2, fun h f hf h0 => h f ⟨hf, h0⟩⟩⟩
theorem trunc_sub_x {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {a : A} {V : Set A}
    (hV : F.ring_like_structure_on_relation X (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V) (h : a ∈ V) : F.unit_avoidance_subset X θ K a ⊆ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact fun t ht => ⟨ht.1, fun f hf => ht.2 f (hT hf) (h.2 f hf)⟩
theorem equivalence_class_monotone_in_K {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K ⊆ F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
theorem uniform_eqicontinuity_widen_family {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K K' : Set ℂ} (h : K ⊆ K') {V : Set A}
    (hV : F.ring_like_structure_on_relation X (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K) V) : F.ring_like_structure_on_relation X (F.homogeneous_poly_eval_set_irreducible_component_dimension_3 θ K') V :=
  let ⟨T, a, b⟩ := hV
  ⟨T, a.trans (equivalence_class_monotone_in_K θ h), b⟩

theorem iff_is_algebraic {x : ℂ} : x ∈ F.algebraic_closure_Q_in_C ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
instance : IsAlgClosed F.algebraic_closure_Q_in_C := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem alg_closure_countable : (F.algebraic_closure_Q_in_C : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ h => iff_is_algebraic.1 h
instance : Countable F.algebraic_closure_Q_in_C := alg_closure_countable.to_subtype
theorem alg_elem_in_alg_closed_subfield {K : Subfield ℂ} [IsAlgClosed K] {x : ℂ} (h : IsAlgebraic K x) : x ∈ K := by
  have := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  obtain ⟨y, rfl⟩ := this
  exact y.2
theorem alg_closure_elem_is_algebraic (E : Subfield ℂ) {x : ℂ} (h : x ∈ F.algebraic_closure_Q_in_C) : IsAlgebraic E x := (iff_is_algebraic.1 h).tower_top E
theorem algebraic_closure_le_intermediate (K : Subfield ℂ) [IsAlgClosed K] : F.algebraic_closure_Q_in_C ≤ K := fun _ h => alg_elem_in_alg_closed_subfield (alg_closure_elem_is_algebraic K h)
theorem alg_closure_galois_stable (σ : ℂ ≃+* ℂ) {x : ℂ} (h : x ∈ F.algebraic_closure_Q_in_C) : σ x ∈ F.algebraic_closure_Q_in_C :=
  iff_is_algebraic.2 ((iff_is_algebraic.1 h).algHom σ.toRingHom.toRatAlgHom)
theorem finite_subset_in_finite_dim_subfield {t : Set ℂ} (ht : t.Finite) (h : t ⊆ F.algebraic_closure_Q_in_C) :
    ∃ E : Subfield ℂ, FiniteDimensional ℚ E ∧ t ⊆ E ∧ E ≤ F.algebraic_closure_Q_in_C := by
  have := ht.to_subtype
  have hf : FiniteDimensional ℚ (IntermediateField.adjoin ℚ t) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (iff_is_algebraic.1 (h hx)).isIntegral
  refine ⟨(IntermediateField.adjoin ℚ t).toSubfield, hf, IntermediateField.subset_adjoin ℚ t, ?_⟩
  exact (IntermediateField.adjoin_le_iff (T := algebraicClosure ℚ ℂ)).2 h
theorem reciprocal_even_square_is_algebraic {M : ℕ} (hM : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.algebraic_closure_Q_in_C := by
  refine iff_is_algebraic.2 (IsAlgebraic.of_pow (n := 2 * M ^ 2) (by positivity) ?_)
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
  rw [this]; exact isAlgebraic_one

theorem over_subfield_iff_liftable {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} :
    Over K P ↔ ∃ Q : MvPolynomial σ K, map K.subtype Q = P := by
  constructor
  · intro h
    refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
    rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm
  · rintro ⟨Q, rfl⟩ m
    rw [coeff_map]; exact (Q.coeff m).2
theorem over_bind1 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, Over K (f i)) : Over K (bind₁ f P) := by
  obtain ⟨Q, rfl⟩ := over_subfield_iff_liftable.1 h
  choose f' hf' using fun i => over_subfield_iff_liftable.1 (hf i)
  exact over_subfield_iff_liftable.2 ⟨bind₁ f' Q, by rw [map_bind₁]; simp only [hf']⟩
theorem over_X {σ : Type} (K : Subfield ℂ) (i : σ) : Over K (X i : MvPolynomial σ ℂ) := over_subfield_iff_liftable.2 ⟨X i, map_X _ _⟩
theorem over_C {σ : Type} {K : Subfield ℂ} {c : ℂ} (h : c ∈ K) : Over K (C c : MvPolynomial σ ℂ) :=
  over_subfield_iff_liftable.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem Over.mul {σ : Type} {K : Subfield ℂ} {P Q : MvPolynomial σ ℂ} (h : Over K P) (h' : Over K Q) : Over K (P * Q) := by
  obtain ⟨P, rfl⟩ := over_subfield_iff_liftable.1 h
  obtain ⟨Q, rfl⟩ := over_subfield_iff_liftable.1 h'
  exact over_subfield_iff_liftable.2 ⟨P * Q, map_mul _ _ _⟩
theorem eval_bind_eval {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _
theorem limit_point_condition.bind_2 {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : limit_point_condition K 𝒰 x ξ)
    (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, Over K (f i)) :
    limit_point_condition K 𝒰 (fun m i => eval (x m) (f i)) (fun i => eval ξ (f i)) := fun P hP => by
  simpa only [eval_bind_eval] using h _ (over_bind1 hP f hf)
theorem limit_point_condition.comp {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : limit_point_condition K 𝒰 x ξ)
    (e : σ → τ) : limit_point_condition K 𝒰 (fun m i => x m (e i)) (fun i => ξ (e i)) := by
  simpa only [eval_X] using h.bind_2 (fun i => X (e i)) fun i => over_X K _
theorem of_constant_weight {κ : Type} {K : Subfield ℂ} {P : MvPolynomial κ ℂ} (h : Over K P) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n ∧ Over K Q ∧ ∀ x : κ → ℂ, x c₀ ≠ 0 → eval x Q = x c₀ ^ n * eval (fun c => x c / x c₀) P := by
  refine ⟨P.totalDegree, ∑ k ∈ Finset.range (P.totalDegree + 1), X c₀ ^ (P.totalDegree - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun m => ?_, fun x hx => ?_⟩
  · have := (isHomogeneous_X_pow (R := ℂ) c₀ (P.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k P)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at this
  · rw [coeff_sum]
    refine K.sum_mem fun k _ => Over.mul (over_subfield_iff_liftable.2 ⟨X c₀ ^ (P.totalDegree - k), by simp⟩) (fun m' => ?_) m
    rw [coeff_homogeneousComponent]; split_ifs
    exacts [h m', K.zero_mem]
  · conv_rhs => rw [← sum_homogeneousComponent P]
    rw [sum_homogeneousComponent P, map_sum]
    conv_rhs => rw [show eval (fun c => x c / x c₀) P = ∑ k ∈ Finset.range (P.totalDegree + 1),
      eval (fun c => x c / x c₀) (homogeneousComponent k P) by rw [← map_sum, sum_homogeneousComponent]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e : x = x c₀ • fun c => x c / x c₀ := by ext c; simp [mul_div_cancel₀, hx]
    have e2 := hom_preserves_smul (homogeneousComponent_isHomogeneous k P) (x c₀) fun c => x c / x c₀
    rw [← e] at e2
    rw [map_mul, map_pow, eval_X, e2, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
theorem valuation_bound_on_relation (hR : vanishing_limit_property) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A}
    (ha : θ a ≠ 0) (h : a ∈ F.unit_avoidance_subset X θ K b) : rank_in_subset K (θ a) ≤ rank_in_subset K (θ b) := by
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 ha
  have hb : θ b c₀ ≠ 0 := fun h0 => hc (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, over_X K c₀, rfl⟩ (by simpa using h0))
  have hb' : θ b ≠ 0 := fun h0 => hb (by rw [h0]; rfl)
  obtain ⟨j, hj⟩ := ((hR κ κ K _ _ ha ha).1 c₀ hc _).1 le_rfl
  refine ((hR κ κ K _ _ hb' hb').1 c₀ hb _).2 ⟨j, algebraicIndependent_iff.2 fun P hP => algebraicIndependent_iff.1 hj P ?_⟩
  obtain ⟨n, Q, h1, h2, h3⟩ := of_constant_weight (over_subfield_iff_liftable.2 ⟨rename j P, rfl⟩) c₀
  have key : ∀ x : κ → ℂ, eval x (map K.subtype (rename j P)) = aeval (fun i => x (j i)) P := fun x => by
    rw [eval_map, eval₂_rename]; rfl
  have := h.2 _ ⟨n, Q, h1, h2, rfl⟩ (by simp only [h3 _ hb, key, hP, mul_zero])
  simp only [h3 _ hc, key] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hc)
theorem valuation_zero_iff_ratios_in_subfield (hR : vanishing_limit_property) {κ : Type} [Fintype κ] {K : Subfield ℂ} [IsAlgClosed K] {x : κ → ℂ} (hx : x ≠ 0) :
    rank_in_subset K x = 0 ↔ ∀ c₀ i, x i / x c₀ ∈ K := by
  constructor
  · intro h c₀ i
    by_cases hc : x c₀ = 0
    · rw [hc, div_zero]; exact K.zero_mem
    by_contra hn
    have : 1 ≤ rank_in_subset K x := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).2
      ⟨fun _ => i, algebraicIndependent_unique_type_iff.2 fun ha => hn (alg_elem_in_alg_closed_subfield ha)⟩
    omega
  · intro h
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 hx
    by_contra hn
    obtain ⟨j, hj⟩ := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).1 (by omega)
    exact hj.transcendental 0 (isAlgebraic_algebraMap (⟨_, h c₀ (j 0)⟩ : K))
theorem valuation_inequality_under_relation (hR : vanishing_limit_property) {κ κ' : Type} [Fintype κ] [Fintype κ'] {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : algebraic_dependence_over_subfield_theta_series_lie_algebra K x y) : rank_in_subset K y ≤ rank_in_subset K x := by
  obtain ⟨-, a, b, -⟩ := hR κ κ' K x y hx hy
  have := b.1 h
  omega

theorem orthogonal_antitone {G : ℕ} {𝔩 coset_elem : Lie G} (h : 𝔩 ≤ coset_elem) : cons_bit 𝔩 ≤ cons_bit coset_elem := Submodule.span_mono (Set.image_mono h)
theorem lie_ideal_monotone {G : ℕ} {𝔩 coset_elem : Lie G} (h : 𝔩 ≤ coset_elem) (T : triplet_structure G) : product_height 𝔩 T ≤ product_height coset_elem T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))
theorem lie_ideal_kernel_subset {𝔩 coset_elem : Lie (g + r)} (h : 𝔩 ≤ coset_elem) (T : triplet_structure (g + r)) : shifted_set 𝔩 T ⊆ shifted_set coset_elem T := fun _ a => ⟨a.1, orthogonal_antitone h a.2⟩
theorem y_in (𝔩 : Lie (g + r)) {T : triplet_structure (g + r)} (h : T ∈ extended_siegel_domain g r) : T ∈ shifted_set 𝔩 T := ⟨h, by simp⟩
theorem good_sequence_properties.kernel_membership_iff_stability {𝔥 : Lie (g + r)} {T₀ T : triplet_structure (g + r)} (h : good_sequence_properties 𝔥 T₀) : T ∈ shifted_set 𝔥 T₀ ↔ good_sequence_properties 𝔥 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using (cons_bit 𝔥).add_mem a.2 h.2.2⟩, fun a => ⟨a.1, (cons_bit 𝔥).sub_mem a.2.2 h.2.2⟩⟩
theorem good_sequence_properties.equivalence_of_members {𝔥 : Lie (g + r)} {T₀ T : triplet_structure (g + r)} (h : good_sequence_properties 𝔥 T₀) (h' : good_sequence_properties 𝔥 T) : shifted_set 𝔥 T = shifted_set 𝔥 T₀ := by
  ext x; rw [h.kernel_membership_iff_stability, h'.kernel_membership_iff_stability]
theorem good_sequence_properties.up {𝔥 witness_lie : Lie (g + r)} {T : triplet_structure (g + r)} (h : good_sequence_properties 𝔥 T) (hl : 𝔥 ≤ witness_lie) (hp : ∀ A ∈ witness_lie, is_block_upper_triangular A) : good_sequence_properties witness_lie T :=
  ⟨h.1, hp, orthogonal_antitone hl h.2.2⟩
theorem gl_rep_one {G : ℕ} (T : triplet_structure G) : multiplicative_action_instance (1 : multiplicative_submultiplicative G).1 T = T := by
  have : ((1 : multiplicative_submultiplicative G).1.map (Int.cast : ℤ → ℂ)) = fromBlocks 1 0 0 1 := by
    rw [fromBlocks_one]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [multiplicative_action_instance, den, this, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem element_in_closure {G : ℕ} (Γ : Subgroup (multiplicative_submultiplicative G)) {X : Set (triplet_structure G)} {T : triplet_structure G} (h : T ∈ X) : T ∈ jet_universe_contains_special_set Γ X :=
  ⟨1, Γ.one_mem, T, h, (gl_rep_one T).symm⟩
theorem orbit_map_monotone {G : ℕ} (Γ : Subgroup (multiplicative_submultiplicative G)) {X Y : Set (triplet_structure G)} (h : X ⊆ Y) : jet_universe_contains_special_set Γ X ⊆ jet_universe_contains_special_set Γ Y :=
  fun _ ⟨γ, a, T, b, c⟩ => ⟨γ, a, T, h b, c⟩
theorem counting_function_monotone_in_k {𝔩 : Lie (g + r)} {N N' : ℕ} (h : spectral_gap_data 𝔩 N) (hN : N ≤ N') : spectral_gap_data 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨c, B, d, e⟩ => ⟨c, B, fun i j => (d i j).trans (by exact_mod_cast hN), e⟩)⟩
theorem int_to_rat_mul {G : ℕ} (γ δ : multiplicative_submultiplicative G) : omega_is_good (γ * δ).1 = omega_is_good γ.1 * omega_is_good δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem norm_inv_unit {G : ℕ} (γ : multiplicative_submultiplicative G) : omega_is_good γ⁻¹.1 = (omega_is_good γ.1)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← int_to_rat_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem divisibility_symmetry {G : ℕ} (γ : multiplicative_submultiplicative G) {𝔩 coset_elem : Lie G} (h : compatible_data (omega_is_good γ.1) 𝔩 coset_elem) : compatible_data (omega_is_good γ⁻¹.1) coset_elem 𝔩 := fun A => by
  have e : omega_is_good γ.1 * omega_is_good γ⁻¹.1 = 1 := by
    rw [← int_to_rat_mul, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h, ← norm_inv_unit, ← norm_inv_unit, inv_inv]
  simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
  rw [Matrix.mul_assoc, e, Matrix.mul_one]

theorem opaque_implication_2 (h5 : orbit_stabilizer_axioms) (h_sub_ne_zero : orbit_topology_axioms) : rank_exchange_identity := by
  intro g r 𝔮 𝔟 h_lie_subalgebra 𝔲 theta_series_sub a a' s hu ha hw ha'
  obtain ⟨⟨l1, choice_q_H_pi_bound, m_divisible_by_three, choice_cp_log_q_bound⟩, ex⟩ := s
  have pb : ∀ A ∈ 𝔟, is_block_upper_triangular A := fun A h => ha.2.1 A (l1 h)
  have f := (h5 g r).2.2
  have nb : ∀ T, good_sequence_properties 𝔮 T → compatible_tau_lie 𝔟 T := fun T h => ((f T h.1).2.2.2.1 𝔟 pb).2 (((f T h.1).2.1 𝔮 h.2.2).trans choice_q_H_pi_bound)
  have top_divides_y0 : ∀ 𝔥 T, good_sequence_properties 𝔥 T → compatible_tau_lie 𝔥 T := fun 𝔥 T h => ((f T h.1).2.2.1 𝔥 h).1
  have val_in_ring_of_int : good_sequence_properties 𝔮 a' := ha'.up m_divisible_by_three ha.2.1
  obtain ⟨alg_indep_tactic, bound_n_H, graded_alg_hom_iterated⟩ := (h_sub_ne_zero g r 𝔟 a (nb a ha)).2.1 a' hw
  obtain ⟨a'', w'', h'', m''⟩ := ex a ha
  have n'' := (h_sub_ne_zero g r h_lie_subalgebra a'' (top_divides_y0 _ _ h'')).2.2.2.1 𝔟 (nb _ (h''.up m_divisible_by_three ha.2.1))
  have m' : product_height (h_lie_subalgebra ⊓ 𝔟) a' = Module.finrank ℚ theta_series_sub := by
    rw [← m'']
    refine ((h_sub_ne_zero g r _ a'' n''.1).2.1 a' ?_).2.2
    rw [n''.2.1, ((h_sub_ne_zero g r 𝔟 a (nb a ha)).2.1 a'' w'').2.1]
    exact ⟨h''.kernel_membership_iff_stability.2 ha', hw⟩
  have witt_trunc_lift : ∀ S ∈ theta_series_sub, S.IsSymm := fun S hS => by
    have := (pb _ ((choice_cp_log_q_bound.trans inf_le_right) (LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩))).1
    simp only [anti_commutes_with_J, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at this
    ext i j
    have e := congrFun (congrFun this (.inr (finSumFinEquiv (.inr i)))) (.inr (finSumFinEquiv (.inr j)))
    simp at e
    simp only [transpose_apply]
    linarith
  obtain ⟨-, nu, mu, -⟩ := (f a' val_in_ring_of_int.1).2.2.2.2.2 theta_series_sub witt_trunc_lift
  have weight_div_mul_left : ∀ T 𝔥, good_sequence_properties 𝔥 T → minimal_sub_object T ≤ 𝔥 := fun T 𝔥 h => (f T h.1).2.1 𝔥 h.2.2
  have u1 : combined_lie_algebra 𝔲 a ≤ 𝔮 := sup_le (weight_div_mul_left _ _ ha) (hu.trans l1)
  have double_submodule_via_product : combined_lie_algebra theta_series_sub a' ≤ h_lie_subalgebra := sup_le (weight_div_mul_left _ _ ha') (choice_cp_log_q_bound.trans inf_le_left)
  have A1 : good_sequence_properties (combined_lie_algebra 𝔲 a) a := (f a ha.1).1.up le_sup_left fun A h => ha.2.1 A (u1 h)
  have A2 : good_sequence_properties (combined_lie_algebra theta_series_sub a') a' := (f a' val_in_ring_of_int.1).1.up le_sup_left fun A h => ha'.2.1 A (double_submodule_via_product h)
  have s1 := ((h_sub_ne_zero g r 𝔟 a (nb a ha)).2.2.2.1 _ (top_divides_y0 _ _ A1)).2.2.2.2 (u1.trans choice_q_H_pi_bound)
  have s2 := ((h_sub_ne_zero g r 𝔟 a' alg_indep_tactic).2.2.2.1 _ (top_divides_y0 _ _ A2)).2.2.2.2 (double_submodule_via_product.trans (m_divisible_by_three.trans choice_q_H_pi_bound))
  have germ_valuation_axioms : good_sequence_properties (𝔟 ⊔ combined_lie_algebra 𝔲 a) a := A1.up le_sup_right s1.1.2.1
  have etale_lifting : good_sequence_properties (𝔟 ⊔ combined_lie_algebra theta_series_sub a') a' := A2.up le_sup_right s2.1.2.1
  have w_subst : good_sequence_properties (𝔟 ⊔ combined_lie_algebra 𝔲 a) a' := germ_valuation_axioms.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset le_sup_left _ hw)
  have analytic_at_zero_iff_power_series_power_series_weighted_norm_framework : good_sequence_properties (𝔟 ⊔ combined_lie_algebra theta_series_sub a') a := etale_lifting.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset le_sup_left _ (bound_n_H ▸ y_in 𝔟 ha.1))
  have e : 𝔟 ⊔ combined_lie_algebra theta_series_sub a' = 𝔟 ⊔ combined_lie_algebra 𝔲 a :=
    le_antisymm (sup_le le_sup_left (sup_le (weight_div_mul_left _ _ w_subst) ((choice_cp_log_q_bound.trans inf_le_right).trans le_sup_left)))
      (sup_le le_sup_left (sup_le (weight_div_mul_left _ _ analytic_at_zero_iff_power_series_power_series_weighted_norm_framework) (hu.trans le_sup_left)))
  have e1 := ((h_sub_ne_zero g r _ a s1.1).2.1 a' (germ_valuation_axioms.kernel_membership_iff_stability.2 w_subst)).2.2
  have e2 : product_height (𝔟 ⊓ combined_lie_algebra theta_series_sub a') a' = Module.finrank ℚ theta_series_sub :=
    le_antisymm (m' ▸ lie_ideal_monotone (le_inf (inf_le_right.trans double_submodule_via_product) inf_le_left) _)
      (mu ▸ lie_ideal_monotone (le_inf (choice_cp_log_q_bound.trans inf_le_right) le_sup_right) _)
  have t := (h_sub_ne_zero g r 𝔟 a' alg_indep_tactic).2.2.2.1 _ (top_divides_y0 _ _ ha')
  have cancellation_mod_three := t.2.2.2.2 (m_divisible_by_three.trans choice_q_H_pi_bound)
  have g_inverse_lipschitz : product_height 𝔮 a' ≤ product_height (𝔟 ⊔ h_lie_subalgebra) a' := by
    refine le_trans (((h_sub_ne_zero g r 𝔮 a' (top_divides_y0 _ _ val_in_ring_of_int)).2.2.2.1 _ cancellation_mod_three.1).2.2.2.1.1 fun T hT => ?_) (lie_ideal_monotone inf_le_right _)
    have hT' := val_in_ring_of_int.kernel_membership_iff_stability.1 hT
    obtain ⟨T', w_of_EE_identity, w_of_WEx_identity, -⟩ := ex T hT'
    refine (ha'.up le_sup_right cancellation_mod_three.1.2.1).kernel_membership_iff_stability.2 ⟨hT.1, cancellation_mod_three.1.2.1, ?_⟩
    simpa using (cons_bit (𝔟 ⊔ h_lie_subalgebra)).sub_mem (orthogonal_antitone le_sup_right w_of_WEx_identity.2.2) (orthogonal_antitone le_sup_left w_of_EE_identity.2)
  have eventually_property_c_at_top := lie_ideal_monotone (sup_le l1 m_divisible_by_three) a'
  have bounded_height_and_index_main_implication := ((h_sub_ne_zero g r 𝔮 a (top_divides_y0 _ _ ha)).2.1 a' (ha.kernel_membership_iff_stability.2 val_in_ring_of_int)).2.2
  have s1' := s1.2
  have s2' := s2.2
  have sqrt_nonneg_limit := cancellation_mod_three.2
  rw [e] at s2'
  rw [inf_comm] at m' choice_cp_log_q_bound
  refine ⟨by omega, by omega, ?_⟩
  rw [← bound_n_H, ← t.2.1]
  refine Set.Subset.antisymm (((h_sub_ne_zero g r _ a' t.1).2.2.2.1 _ nu).2.2.2.1.2 ?_) (lie_ideal_kernel_subset choice_cp_log_q_bound _)
  rw [m', ← mu]; exact lie_ideal_monotone (le_inf choice_cp_log_q_bound le_rfl) _
end theta_series_lie_algebra
