module

public import Proofs.integral_covering_existence

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem order_monotone_in_degree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_structure g P)
    (hg : g ≤ g') : bounded_height_number_field_structure g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem vanishing_order_monotone {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : bounded_dependence_with_constant g y x) (hg : g ≤ g') : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, order_monotone_in_degree hb hg, h0⟩

private theorem poly_relation_monotone_in_degree_variant {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K}
    (h : bounded_rational_expression g w x) (hg : g ≤ g') : bounded_rational_expression g' w x := by
  obtain ⟨a, b, ha, hb, h0, h1⟩ := h
  exact ⟨a, b, order_monotone_in_degree ha hg, order_monotone_in_degree hb hg, h0, h1⟩

private theorem singleton_element {τ K : Type} [CommRing K] (y : τ → K) (i : τ) :
    bounded_dependence_with_constant 1 y (y i) := by
  classical
  refine ⟨X (some i) - X none, sub_ne_zero.mpr fun h => Option.some_ne_none i (X_injective h),
    ⟨?_, ?_⟩, ?_⟩
  · exact (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  · have hsub : (X (some i) - X none : MvPolynomial (Option τ) ℤ).support ⊆
        {Finsupp.single (some i) 1, Finsupp.single none 1} := by
      refine (support_sub _ _ _).trans ?_
      rw [support_X, support_X]
      intro m hm
      simp only [Finset.mem_union, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
    have hcoeff : ∀ m, ((X (some i) - X none : MvPolynomial (Option τ) ℤ).coeff m).natAbs ≤ 1 := by
      intro m
      rw [coeff_sub, coeff_X, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, _
        ≤ ∑ _m ∈ (X (some i) - X none : MvPolynomial (Option τ) ℤ).support, 1 :=
          Finset.sum_le_sum fun m _ => hcoeff m
      _ ≤ 2 ^ 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · simp

private theorem approximant_is_algebraic {τ K : Type} [Field K] [CharZero K] {e : ℕ} {y : τ → K}
    {x : K} (hy : AlgebraicIndependent ℚ y) (h : bounded_dependence_with_constant e y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  by_contra hx
  have hind : AlgebraicIndependent ℚ fun o : Option τ => o.elim x y :=
    (hy.option_iff_transcendental x).mpr hx
  have morphism_evaluation_at_points : AlgebraicIndependent ℤ fun o : Option τ => o.elim x y :=
    hind.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int
  obtain ⟨H, hH, -, h0⟩ := h
  exact hH (morphism_evaluation_at_points (h0.trans (map_zero _).symm))

private theorem eval₂_mem {σ K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K)
    (v : σ → K) (boolean_component_weight : ∀ i, v i ∈ L) (q : MvPolynomial σ ℤ) :
    eval₂Hom (Int.castRingHom K) v q ∈ L := by
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact mul_mem hp (boolean_component_weight i)

private theorem val_cons_decomposition_poly_valuation_coefficient_bounds {R : Type} [CommRing R] (x : ℕ → R) (m : Bool × List ℕ) (p : signed_nat_list) :
    signed_nat_list.val x (m :: p) = (if m.1 then -1 else 1) * (m.2.map x).prod + signed_nat_list.val x p := by
  simp [signed_nat_list.val]

private theorem val_append {R : Type} [CommRing R] (x : ℕ → R) (p q : signed_nat_list) :
    signed_nat_list.val x (p ++ q) = signed_nat_list.val x p + signed_nat_list.val x q := by
  simp [signed_nat_list.val]

private theorem val_flatMap {R α : Type} [CommRing R] (x : ℕ → R) (l : List α) (f : α → signed_nat_list) :
    signed_nat_list.val x (l.flatMap f) = (l.map fun a => signed_nat_list.val x (f a)).sum := by
  induction l with
  | nil => simp [signed_nat_list.val]
  | cons a l ih => rw [List.flatMap_cons, val_append, ih, List.map_cons, List.sum_cons]

private theorem val_filter_pad_mult {R : Type} [CommRing R] (x : ℕ → R) (N k : ℕ) (p : signed_nat_list)
    (hp : ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    signed_nat_list.val x (p.map fun m => (m.1, m.2.filter (· < N) ++ List.replicate k N)) =
      signed_nat_list.val x p * x N ^ k := by
  induction p with
  | nil => simp [signed_nat_list.val]
  | cons m p ih =>
    rw [List.map_cons, val_cons_decomposition_poly_valuation_coefficient_bounds, val_cons_decomposition_poly_valuation_coefficient_bounds, ih fun m' hm' => hp m' (List.mem_cons_of_mem _ hm'),
      add_mul]
    have hf : m.2.filter (· < N) = m.2 :=
      List.filter_eq_self.2 fun i hi => by simpa using hp m (List.mem_cons_self ..) i hi
    simp only [hf, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
    ring

private theorem val_expansion_kahler_differential_scheme_theory {R : Type} [CommRing R] (x : ℕ → R) (N : ℕ) (w : List signed_nat_list)
    (hw : ∀ p ∈ w, ∀ m ∈ p, ∀ i ∈ m.2, i < N) :
    signed_nat_list.val x (signed_nat_list.pad_with_N N w) =
      x N ^ w.length + (w.zipIdx.map fun c => signed_nat_list.val x c.1 * x N ^ c.2).sum := by
  rw [signed_nat_list.pad_with_N, val_cons_decomposition_poly_valuation_coefficient_bounds, val_flatMap]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, List.map_replicate, List.prod_replicate]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  exact val_filter_pad_mult x N c.2 c.1 (hw c.1 (List.fst_mem_of_mem_zipIdx hc))

private theorem list_range_zipIdx_sum_eq_finset_sum {M : Type} [AddCommMonoid M] (r : ℕ → signed_nat_list) (F : signed_nat_list → ℕ → M)
    (d : ℕ) : ((((List.range d).map r).zipIdx).map fun c => F c.1 c.2).sum =
      ∑ k ∈ Finset.range d, F (r k) k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

private theorem rename_preserves_coeff_natAbs_sum {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
    (p : MvPolynomial σ ℤ) :
    ∑ m ∈ (rename f p).support, ((rename f p).coeff m).natAbs =
      ∑ m ∈ p.support, (p.coeff m).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have bound_monotone_exponent : ∀ m c, c ≤ G^[m] c := by
    intro m
    induction m with
    | zero => intro c; rfl
    | succ m ih =>
      intro c
      rw [Function.iterate_succ_apply']
      exact (ih c).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 _) |>.trans' (by omega))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (bound_monotone_exponent k b)

theorem instance_kahler_differential_scheme_theory_4 : main_convergence_statement_kahler_differential_scheme_theory := by
  intro dual f_is_additive h G G' hL hsize hS hmonic h_range_encard h_intro_45 g K ι _ _ _ a n Y w hcard hY hw htop
  classical
  obtain ⟨hG, hGG'⟩ := hL
  let c : Empty → K := fun k => k.elim
  let e : Fin (a + n) ≃ Fin a ⊕ Fin n := finSumFinEquiv.symm
  let T : Fin (a + n) → K := Y ∘ e
  have hT : AlgebraicIndependent ℚ T := hY.comp e e.injective
  have hTY : Set.range T = Set.range Y := e.surjective.range_comp Y
  let w' : (Fin a ⊕ Fin n) ⊕ ι → K := Sum.elim Y w
  have hmem : ∀ z : K, z ∈ gen w' := fun z => by
    change z ∈ gen (Sum.elim Y w)
    rw [htop]
    exact IntermediateField.mem_top
  have h_bounded_dependence_23 : ∀ l, bounded_dependence_with_constant g Y (w' l) := by
    rintro (j | l)
    · exact vanishing_order_monotone (singleton_element Y j) (by rcases j with j | j <;> (have := j.pos; omega))
    · exact hw l
  have halg : ∀ z : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range T)) z := by
    intro z
    have hz := hmem z
    rw [hTY]
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact approximant_is_algebraic hY (h_bounded_dependence_23 l)
    | algebraMap q =>
      exact isAlgebraic_algebraMap (R := Algebra.adjoin ℚ (Set.range Y))
        (⟨algebraMap ℚ K q, Subalgebra.algebraMap_mem _ q⟩ : Algebra.adjoin ℚ (Set.range Y))
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
    | mul x y _ _ hx hy => exact hx.mul hy
  have h_transcendence_basis : IsTranscendenceBasis ℚ T := by
    rw [hT.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨halg⟩
  have hbot : gen c = ⊥ := by
    change IntermediateField.adjoin ℚ (Set.range c) = ⊥
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : Algebra.IsIntegral ℚ (gen c) := by rw [hbot]; infer_instance
  have hbasis : IsTranscendenceBasis (gen c) T :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (gen c)).1 h_transcendence_basis
  obtain ⟨D, h_dual_result_2, h_matrix_identity_2⟩ := dual K (gen c) (a + n) T hbasis
  have hfg : (⊤ : IntermediateField (gen c) K).FG := by
    refine ⟨(Set.finite_range w').toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, eq_top_iff]
    intro z _
    have h1 : IntermediateField.adjoin ℚ (Set.range w') ≤
        (IntermediateField.adjoin (gen c) (Set.range w')).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin (gen c) (Set.range w'))
    exact h1 (hmem z)
  let option_option_family_morphism : bounded_height_framework.V.transcendence_data_diophantine_approximation_framework_2 :=
    { K := K
      κ := gen c
      fg_condition := ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
      fg := hfg
      s := a + n
      T := T
      basis := hbasis
      D := D
      vertical := h_dual_result_2
      dual := h_matrix_identity_2 }
  have h_intro_var_32 : Field.field_extension_data (3 * g + 1) option_option_family_morphism Y c w' := by
    refine ⟨hY, rfl, ?_, ?_, fun k => k.elim, fun l => vanishing_order_monotone (h_bounded_dependence_23 l) (by omega),
      fun i => vanishing_order_monotone (singleton_element Y (e i)) (by omega)⟩
    · change IntermediateField.adjoin ℚ (Set.range (Sum.elim c w')) = ⊤
      rw [Set.Sum.elim_range, Set.range_eq_empty, Set.empty_union]
      exact htop
    · change Fintype.card (Fin a ⊕ Fin n) + Fintype.card Empty +
        Fintype.card ((Fin a ⊕ Fin n) ⊕ ι) + (a + n) ≤ 3 * g + 1
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty]
      omega
  obtain ⟨ϑ, W, h_threshold_pos, h_bound_71, h_int_structure, bounded_integral_power_and_root, -, -, hrep⟩ := hmonic (3 * g + 1) option_option_family_morphism _ _ _ Y c w' h_intro_var_32
  let x : ℕ → K := fun k => if hk : k < a + n then T ⟨k, hk⟩ else if k = a + n then ϑ else 0
  have h_prod_ne_zero_2 : ∀ i : Fin (a + n), x i = T i := fun i => by simp [x, i.isLt]
  have h_alpha_coord_eq : x (a + n) = ϑ := by simp [x]
  let φ : Empty ⊕ Fin (a + n) → ℕ := Sum.elim (fun k => k.elim) fun i => (i : ℕ)
  have hφ : Function.Injective φ := by
    rintro (k | i) (k' | i') hii
    · exact k.elim
    · exact k.elim
    · exact k'.elim
    · exact congrArg Sum.inr (Fin.ext hii)
  have hxφ : x ∘ φ = Sum.elim c T := by
    funext k
    rcases k with k | i
    · exact k.elim
    · exact h_prod_ne_zero_2 i
  have h_renamed_witness := fun k => (f_is_additive [] []).2.2.2.2.2.2 (rename φ (W.coeff k))
  choose r hr using h_renamed_witness
  let omega_matrix_def : List signed_nat_list := (List.range W.natDegree).map r
  have vars_subset_s : ∀ p ∈ omega_matrix_def, ∀ m ∈ p, ∀ i ∈ m.2, i < a + n := by
    intro p hp m hm i hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
    have hsupp := (hr k).2.2 m hm
    have boolean_component_weight : i ∈ (rename φ (W.coeff k)).vars := by
      rw [mem_vars_iff_mem_support]
      exact ⟨_, hsupp, by rw [Multiset.toFinsupp_support]; simpa using hi⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename φ _ boolean_component_weight)
    rcases v with v | v
    · exact v.elim
    · exact v.isLt
  have complex_sign_to_zmod2 : ∀ k, signed_nat_list.val x (r k) = ring_hom_from_pq c T (W.coeff k) := by
    intro k
    rw [(f_is_additive (r k) []).2.2.2.2.2.1 K x, (hr k).1, aeval_rename, hxφ]
    rfl
  have hW : (signed_nat_list.pad_with_N (a + n) omega_matrix_def).val x = 0 := by
    rw [val_expansion_kahler_differential_scheme_theory x (a + n) omega_matrix_def vars_subset_s, list_range_zipIdx_sum_eq_finset_sum r (fun p k => signed_nat_list.val x p * x (a + n) ^ k)]
    simp only [omega_matrix_def, List.length_map, List.length_range, complex_sign_to_zmod2, h_alpha_coord_eq]
    have h1 : poly_eval_via_split_hom c T ϑ W = 0 := bounded_integral_power_and_root
    rw [poly_eval_via_split_hom, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_int_structure.coeff_natDegree,
      map_one, one_mul] at h1
    rw [← h1, add_comm]
  have hind : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i := by
    have : (fun i : Fin (a + n) => x i) = T := funext h_prod_ne_zero_2
    rw [this]
    exact hT
  let L : IntermediateField ℚ K := gen fun i : Fin (a + n + 1) => x i
  have h_tl_upper_bound : ∀ i, T i ∈ L := fun i => by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.castSucc i, rfl⟩
    simpa [h_prod_ne_zero_2] using h1
  have ht_bound_4 : ϑ ∈ L := by
    have h1 := IntermediateField.subset_adjoin ℚ (Set.range fun i : Fin (a + n + 1) => x i)
      ⟨Fin.last _, rfl⟩
    simpa [h_alpha_coord_eq] using h1
  have sum_elim_in_l : ∀ k, Sum.elim c T k ∈ L := by
    rintro (k | i)
    · exact k.elim
    · exact h_tl_upper_bound i
  have aeval_theta_zero : ∀ p : Polynomial (MvPolynomial (Empty ⊕ Fin (a + n)) ℤ), poly_eval_via_split_hom c T ϑ p ∈ L := by
    intro p
    rw [poly_eval_via_split_hom, Polynomial.eval₂_eq_sum_range]
    exact sum_mem fun k _ => mul_mem (eval₂_mem L _ sum_elim_in_l _) (pow_mem ht_bound_4 _)
  have hgen : (gen fun i : Fin (a + n + 1) => x i) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    refine IntermediateField.adjoin_le_iff.mpr ?_ (hmem z)
    rintro _ ⟨j | l, rfl⟩
    · change Y j ∈ L
      have := h_tl_upper_bound (e.symm j)
      simpa [T] using this
    · obtain ⟨q, p, -, -, zero_character_bounded_denominator, h_approx_2⟩ := hrep (3 * g + 1) le_rfl (w l)
        (vanishing_order_monotone (hw l) (by omega))
      have hwl : w l = poly_eval_via_split_hom c T ϑ p / ring_hom_from_pq c T q :=
        eq_div_of_mul_eq zero_character_bounded_denominator (by rw [mul_comm]; exact h_approx_2)
      change w l ∈ L
      rw [hwl]
      exact div_mem (aeval_theta_zero p) (eval₂_mem L _ sum_elim_in_l q)
  have w_integral_x : W.natDegree ≤ G (3 * g + 1) := h_bound_71.1
  have h_encode_bound : Encodable.encode (a, n, omega_matrix_def) ≤ G (g + G (3 * g + 1)) := by
    refine h_range_encard _ a n omega_matrix_def ?_ ?_
    · simp only [omega_matrix_def, List.length_map, List.length_range]
      omega
    · intro p hp
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hp
      refine ⟨?_, fun m hm => ⟨?_, fun i hi => ?_⟩⟩
      · rw [(hr k).2.1, rename_preserves_coeff_natAbs_sum φ hφ]
        exact (h_bound_71.2 k).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      · have hsupp := (hr k).2.2 m hm
        have h1 := le_totalDegree hsupp
        have h2 := (totalDegree_rename_le φ (W.coeff k)).trans (h_bound_71.2 k).1
        have h3 : (Multiset.toFinsupp (m.2 : Multiset ℕ)).sum (fun _ e => e) = m.2.length := by
          exact (Multiset.toFinsupp_sum_eq _).trans (by simp)
        omega
      · have := vars_subset_s _ hp m hm i hi
        omega
  set i₀ := Encodable.encode (a, n, omega_matrix_def) with hi₀
  have h_find_bound : Nat.find (h i₀) ≤ G i₀ := by
    refine le_trans ?_ (hsize i₀)
    exact Finset.single_le_sum (f := fun i => Nat.find (h i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_self i₀))
  have hspec : check_decode_match i₀ (Nat.find (h i₀)) = true := Nat.find_spec (h i₀)
  generalize Nat.find (h i₀) = cn at hspec h_find_bound
  simp only [check_decode_match, hi₀, Encodable.encodek, Option.all_some] at hspec
  obtain ⟨cl, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, h_ne_zero_7⟩ := (Option.any_eq_true _ _).1 hspec
  have h_psi_prop_2 : Encodable.encode cl = cn := Encodable.mem_decode₂.1 (Option.mem_def.2 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat)
  have key := h_intro_45 a n omega_matrix_def cl h_ne_zero_7 K x hind hW hgen
  have hxa : (fun i : Fin a => x i) = Y ∘ Sum.inl := by
    funext i
    have h1 : ((i : ℕ)) < a + n := by omega
    have h2 : (⟨i, h1⟩ : Fin (a + n)) = Fin.castAdd n i := rfl
    simp only [x, h1, dite_true, T, Function.comp_apply, e, h2, finSumFinEquiv_symm_apply_castAdd]
  rw [hxa] at key
  obtain ⟨J, left_kernel_of_one_minus_eps, A, hcomp, hA⟩ := key
  have bound_monotone_exponent : ∀ m b, b ≤ G^[m] b := fun m b => by
    simpa using iterate_monotone_teichmuller_lift_construction_3 hG (Nat.zero_le m) b
  have h_subadditive : ∀ b, 3 * b + 1 ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 3 * b + 1 ≤ (b + 2) ^ 2 := by nlinarith
    exact (h2.trans h1).trans (hG.2 b)
  set g₂ := g + G (3 * g + 1) with hg₂
  have g2_le_iterate : g₂ ≤ G^[3] g := by
    have h1 : G (3 * g + 1) ≤ G (G g) := hG.1 (h_subadditive g)
    have h2 : g ≤ G (G g) := bound_monotone_exponent 2 g
    have h3 := h_subadditive (G (G g))
    change g + G (3 * g + 1) ≤ G (G (G g))
    omega
  set B := G (G (G g₂)) with hB
  have h_b_finite : ∀ z, z ≤ G B → z ≤ G' g := by
    intro z hz
    have h1 : G B ≤ G^[4] (G^[3] g) := (hG.1.iterate 4) g2_le_iterate
    have h2 : G^[4] (G^[3] g) ≤ G^[99] g := by
      rw [← Function.iterate_add_apply]
      exact iterate_monotone_teichmuller_lift_construction_3 hG (by norm_num) g
    exact hz.trans (h1.trans (h2.trans (hGG' g)))
  have h_nonvanishing_11 : G (Encodable.encode cl) ≤ B := by
    rw [h_psi_prop_2]
    exact hG.1 (h_find_bound.trans (hG.1 h_encode_bound))
  have h_bound_ge : ∀ z, z ≤ B → z ≤ G' g := fun z hz => h_b_finite z (hz.trans (bound_monotone_exponent 1 B))
  have h_g_bound_7 : G (3 * g + 1) ≤ B := by
    have h1 : G (3 * g + 1) ≤ g₂ := by omega
    exact h1.trans (bound_monotone_exponent 3 g₂)
  let E : alg_indep_data_algebraic_independence_bounding := ⟨K, Fin a ⊕ Fin n, Y, hY⟩
  have hxB : ∀ i : Fin (a + n + 1), bounded_dependence_with_constant B Y (x i) := by
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [Fin.val_castSucc, h_prod_ne_zero_2]
      exact vanishing_order_monotone (singleton_element Y (e i)) (by have := h_subadditive (3 * g + 1); omega)
    · rw [Fin.val_last, h_alpha_coord_eq]
      exact vanishing_order_monotone h_threshold_pos h_g_bound_7
  refine ⟨J, left_kernel_of_one_minus_eps.trans (h_bound_ge _ h_nonvanishing_11), A, hcomp, fun j => ⟨h_bound_ge _ ((hA j).1.trans h_nonvanishing_11),
    fun i => ?_, fun i => order_monotone_in_degree ((hA j).2.2.1 i) (h_bound_ge _ h_nonvanishing_11),
    order_monotone_in_degree (hA j).2.2.2 (h_bound_ge _ h_nonvanishing_11)⟩⟩
  have hq : bounded_rational_expression B (fun i : Fin (a + n + 1) => x i) ((A j).x i) :=
    poly_relation_monotone_in_degree_variant ((hA j).2.1 i) h_nonvanishing_11
  exact vanishing_order_monotone ((hS.2.1 E B (Fin (a + n + 1))).1 (fun i => x i) _ hxB hq) (h_b_finite _ le_rfl)

end bounded_height_framework.V.extended_scheme_height_properties
