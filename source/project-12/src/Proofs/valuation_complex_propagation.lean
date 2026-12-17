import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField


namespace valuation_edge_propagation

theorem valuation_pair_injectivity {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ')
    (ho : valuation_int_part γ = valuation_int_part γ') : γ = γ' := by
  unfold log_cubed_bound at hl
  unfold valuation_int_part at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem integer_offset_nonneg {A A' M len : ℝ} {o : ℤ} (hlen : 0 < len) (h1 : A' = A - len * o)
    (h2 : A' ≤ M) (h3 : A = M) : 0 ≤ o := by
  have h4 : (0 : ℝ) ≤ len * o := by linarith
  have h5 : (0 : ℝ) ≤ (o : ℝ) := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_neg_of_pos_of_neg hlen hneg]
  exact_mod_cast h5

theorem complex_property_propagation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop)
    (hP : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ → P x → P x') (x0 : C.V) (h0 : P x0) (x : C.V) :
    P x := by
  have back : ∀ z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root z →
      P z → P C.root := by
    intro z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hz
      obtain ⟨d, d', he⟩ := hbc
      exact ih (hP _ _ _ _ (C.symm _ _ he) hz)
  have key : ∀ y z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      P y → P z := by
    intro y z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hy
      obtain ⟨d, d', he⟩ := hbc
      exact hP _ _ _ _ he (ih hy)
  exact key _ _ (C.conn x) (back _ (C.conn x0) h0)

theorem square_nonzero_val_zero {X : Γ} (hX : X ≠ 0) (h_subset_orbit : valuation_int_part X = 0) :
    X ^ 2 ≠ 0 ∧ valuation_int_part (X ^ 2) = 0 := by
  refine ⟨pow_ne_zero 2 hX, ?_⟩
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ),
      valuation_int_part (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
    intro m
    unfold valuation_int_part
    rw [dif_neg WithZero.coe_ne_zero]
    rfl
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hX
  rw [← WithZero.coe_pow, e, toAdd_pow]
  rw [e] at h_subset_orbit
  change -((2 • ofLex (Multiplicative.toAdd m)).2) = 0
  rw [Prod.smul_snd]
  have h2 : (ofLex (Multiplicative.toAdd m)).2 = 0 := by linarith
  rw [h2]
  simp

theorem edge_preserves_square_valuation (hT : choice_nonvanishing) (hE : valuation_comparison_property) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => closure_set D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (X : Γ) (hX : X ≠ 0) (h_subset_orbit : valuation_int_part X = 0) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (h : case_split_max_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2) :
    case_split_max_value D (C.S x').base_valuation (C.S x').δ0 a (algebraMap K F z) = X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hsq := square_nonzero_val_zero hX h_subset_orbit
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  obtain ⟨g, hgt, h1, h2⟩ := (hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg' => (hg g hg').2.2)).1 _ (Set.mem_insert _ _)
  have h_weight_eq_4 : (C.S x).w d g = X ^ 2 := h1.symm.trans h
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_weight_eq_4
    exact hsq.1 h_weight_eq_4.symm
  obtain ⟨ho, hl, -⟩ := hg g hgt
  have hd' : case_split_max_value D ((C.S x').w d') ((C.S x').δ d') a (algebraMap K F z) = X ^ 2 := by
    have h_delta_prime_bound : (C.S x).δ d = (C.S x').δ d' := hδ
    rw [← h_delta_prime_bound, h2]
    apply valuation_pair_injectivity (((C.S x').w d').ne_zero_iff.mpr hg0) hsq.1
    · rw [hl, h_weight_eq_4, hsq.2]
      simp
    · rw [ho, h_weight_eq_4, hsq.2]
      simp
  obtain ⟨h_measure_bound, hdir⟩ := hT K F D (C.S x') a z X hz ha
  obtain ⟨-, hlg, -⟩ := hdir d'
  obtain ⟨permuted_u_nonzero, -, h3, -⟩ := (hE K F D (C.S x').base_valuation (C.S x').base_valuation (C.S x').δ0 a (algebraMap K F z)
    hz' ha (fun _ _ => Iff.rfl)).1 _ (Set.mem_insert _ _)
  apply valuation_pair_injectivity h_measure_bound hsq.1
  · rw [← hlg, hd']
  · rw [h3, (C.S x').valuation_int_zero, hsq.2]

theorem edge_preserves_valuation_comparison (hE : valuation_comparison_property) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => closure_set D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) (q : Fin 3 × Bool) :
    def_valuation_family_main_theorem_9 D ((C.S x).w d) ((C.S x).δ d) (permuted_b a (algebraMap K F z) q) ↔
      def_valuation_family_main_theorem_9 D ((C.S x').w d') ((C.S x').δ d') (permuted_b a (algebraMap K F z) q) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  have hmono := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (by rw [← map_pow, hz, map_neg, map_one]) ha (fun g hgt => (hg g hgt).2.2)
  have h := (hmono.2 q).1
  simp only at hδ
  rw [← hδ]
  exact h

theorem top_implies_disjunction_of_bounds (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (htop : Top S a (algebraMap K F z) X) :
    main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X ∨ ∃ i, exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  by_cases hr : ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q)
  · right
    obtain ⟨q, hq⟩ := hr
    obtain ⟨-, hc⟩ := hC K F D S.base_valuation S.δ0 a (algebraMap K F z) h2 S.alpha_idempotent_on_projection hz' ha q
    obtain ⟨hx, hn, -⟩ := hc hq
    refine ⟨q.1, q.2, hq, ?_, ?_⟩
    · rw [← htop.2.1, hx]; rfl
    · have := htop.2.2.1
      rw [hn] at this
      exact this
  · left
    exact ⟨hr, htop.2.1, htop.2.2.1⟩

theorem direction_weight_equality {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have kernel_nonzero_3 : (2 : F) ≠ 0 := by
    rw [h2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  apply valuation_pair_injectivity
  · exact (Valuation.ne_zero_iff _).mpr kernel_nonzero_3
  · exact (Valuation.ne_zero_iff _).mpr kernel_nonzero_3
  · exact S.size d 2
  · rw [S.valuation_int_zero, h2, S.const d 2]

theorem predicate_implies_transformed_bound (hC : Choice) (hT : choice_nonvanishing) (hO : choice_top_preservation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (s : Bool) (d : S.Dir)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (i, s))) :
    exists_transformed_bound D S.base_valuation S.δ0 (flat_case_split (algebraMap K F z) i a) X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have h_derivation_kernel : S.w d 2 < 1 := by rw [direction_weight_equality S d]; exact h2
  have hex : ∃ q, def_valuation_family_main_theorem_9 D S.base_valuation S.δ0 (permuted_b a (algebraMap K F z) q) := by
    by_contra hno
    have hout : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X := ⟨hno, htop.2.1, htop.2.2.1⟩
    exact (hO K F D S a z X hz ha htop hout d).1 ⟨(i, s), hr⟩
  obtain ⟨⟨j, t⟩, hj⟩ := hex
  obtain ⟨s', hs'⟩ := ((hT K F D S a z X hz ha).2 d).2.2 j ⟨t, hj⟩
  have hij : i = j :=
    ((hC K F D (S.w d) (S.δ d) a _ h_derivation_kernel (S.ap d) hζ ha (j, s')).2 hs').2.2 (i, s) hr
  subst hij
  obtain ⟨hx, hn, -⟩ := (hC K F D S.base_valuation S.δ0 a _ h2 S.alpha_idempotent_on_projection hζ ha (i, t)).2 hj
  refine ⟨t, hj, ?_, ?_⟩
  · exact hx.symm.trans htop.2.1
  · exact hn ▸ htop.2.2.1

theorem opaque_condition_implies_square (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (i : Fin 3) (d : S.Dir)
    (h : exists_transformed_bound D (S.w d) (S.δ d) (flat_case_split (algebraMap K F z) i a) X) :
    case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := by
  obtain ⟨s, hr, hz2, -⟩ := h
  have h_9 : (2 : F) ≠ 0 := by
    have h2 : algebraMap K F 2 ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
    rwa [map_ofNat] at h2
  have exists_lift_with_decomposition : S.w d 2 < 1 := by
    have e : S.w d 2 = S.base_valuation 2 := by
      apply valuation_pair_injectivity ((S.w d).ne_zero_iff.2 h_9) (S.base_valuation.ne_zero_iff.2 h_9) (S.size d 2)
      rw [S.valuation_int_zero]
      have hc := S.const d 2
      rwa [map_ofNat] at hc
    rw [e]
    have hs := S.small
    simpa using hs
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hx := ((hC K F D (S.w d) (S.δ d) a (algebraMap K F z) exists_lift_with_decomposition (S.ap d) hζ ha (i, s)).2 hr).1
  rw [hx]
  exact hz2

theorem valuation_additive_on_product_valuation_edge_propagation_2 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) :
    log_cubed_bound (γ * η) = log_cubed_bound γ + log_cubed_bound η ∧ valuation_int_part (γ * η) = valuation_int_part γ + valuation_int_part η := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hη
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem valuation_additive_on_power_valuation_edge_propagation {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) :
    log_cubed_bound (γ ^ n) = n * log_cubed_bound γ ∧ valuation_int_part (γ ^ n) = n * valuation_int_part γ := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
      toAdd_one, ofLex_zero, Prod.fst_zero, Prod.snd_zero, CharP.cast_eq_zero, zero_mul,
      neg_zero, and_self]
  | succ n ih =>
    rw [pow_succ, (valuation_additive_on_product_valuation_edge_propagation_2 (pow_ne_zero n hγ) hγ).1,
      (valuation_additive_on_product_valuation_edge_propagation_2 (pow_ne_zero n hγ) hγ).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem valuation_zero_implies_equal {γ η : Γ} {len : ℝ} (h0 : γ = 0 ↔ η = 0) (ho : valuation_int_part η = -valuation_int_part γ)
    (hl : log_cubed_bound η = log_cubed_bound γ - len * valuation_int_part γ) (hγ : valuation_int_part γ = 0) : η = γ := by
  by_cases hz : γ = 0
  · rw [hz, ← h0.1 hz]
  · refine valuation_pair_injectivity (fun h => hz (h0.2 h)) hz ?_ ?_
    · rw [hl, hγ]; simp
    · rw [ho, hγ]; simp

theorem power_preserves_valuation_shift {h_gamma_lt h_intro_36 h_eta_ne_one choose_property_x : Γ} {len : ℝ} {n : ℕ} (hn : 0 < n)
    (h1 : h_gamma_lt = 0 ↔ h_eta_ne_one = 0) (h_eq_image : valuation_int_part h_eta_ne_one = -valuation_int_part h_gamma_lt) (l_ne_one : log_cubed_bound h_eta_ne_one = log_cubed_bound h_gamma_lt - len * valuation_int_part h_gamma_lt)
    (h2 : h_intro_36 = 0 ↔ choose_property_x = 0) (surj_witness_2 : valuation_int_part choose_property_x = -valuation_int_part h_intro_36) (linear_le_tower : log_cubed_bound choose_property_x = log_cubed_bound h_intro_36 - len * valuation_int_part h_intro_36)
    (h : h_gamma_lt = h_intro_36 ^ n) : h_eta_ne_one = choose_property_x ^ n := by
  by_cases hz : h_intro_36 = 0
  · have e : h_gamma_lt = 0 := by rw [h, hz, zero_pow hn.ne']
    rw [h1.1 e, h2.1 hz, zero_pow hn.ne']
  · have h_lift_solution : choose_property_x ≠ 0 := fun e => hz (h2.2 e)
    have h_gamma_bound_3 : h_gamma_lt ≠ 0 := by rw [h]; exact pow_ne_zero _ hz
    have eta_le_one_2 : h_eta_ne_one ≠ 0 := fun e => h_gamma_bound_3 (h1.2 e)
    obtain ⟨a1, a2⟩ := valuation_additive_on_power_valuation_edge_propagation hz n
    obtain ⟨g23_has_valuation_one, product_le_exponential⟩ := valuation_additive_on_power_valuation_edge_propagation h_lift_solution n
    refine valuation_pair_injectivity eta_le_one_2 (pow_ne_zero _ h_lift_solution) ?_ ?_
    · rw [l_ne_one, g23_has_valuation_one, linear_le_tower, h, a1, a2]; push_cast; ring
    · rw [h_eq_image, product_le_exponential, surj_witness_2, h, a2]; ring

theorem membership_in_truncated_list {F : Type} [Field F] {L : List F} {g : F} {N : ℕ} (hN : 1 ≤ N)
    (hg : g ∈ L) : g ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hg
  refine ⟨fun j => if j = n then 1 else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · simp only [abs_one]; exact_mod_cast hN
    · simp
  · rw [Finset.prod_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem mem_20_implies_mem_200 {F : Type} [Field F] {L : List F} {g : F} (hg : g ∈ bounded_integer_span_derivation_valuation_complex 20 L) :
    g ∈ bounded_integer_span_derivation_valuation_complex 200 L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by norm_num), rfl⟩

theorem derivation_preserves_transformed_element {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    def_valuation_family_main_theorem_3 D δ (flat_case_split ζ i a) ∈ test_list D δ a ζ := by
  unfold test_list
  refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  refine List.mem_flatMap.2 ⟨0, List.mem_finRange 0, ?_⟩
  refine List.mem_append.2 (Or.inl ?_)
  simp [four_permutations]

theorem valuation_weight_less_than_one {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have kernel_nonzero_3 : (2 : F) ≠ 0 := two_ne_zero
  have e : S.w d 2 = S.base_valuation 2 := by
    refine valuation_pair_injectivity ((Valuation.ne_zero_iff _).2 kernel_nonzero_3) ((Valuation.ne_zero_iff _).2 kernel_nonzero_3)
      (S.size d 2) ?_
    rw [S.valuation_int_zero 2, h2, S.const d 2]
  rw [e]
  simpa using S.small

theorem valuation_propagates_along_edge (hC : Choice) (hE : valuation_comparison_property) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => closure_set D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (X : Γ) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (htop : Top (C.S x') a (algebraMap K F z) X) (i : Fin 3)
    (h : normalization_structure D ((C.S x).w d) ((C.S x).δ d) (flat_case_split (algebraMap K F z) i a) X) :
    normalization_structure D ((C.S x').w d') ((C.S x').δ d') (flat_case_split (algebraMap K F z) i a) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, homogeneous_component_preserved_under_move⟩ := C.edge _ _ he
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have lift_zeros_mod_nilpotent := htop.2.2.2 d'
  have hX : X ≠ 0 := htop.1.1
  have h_subset_orbit : valuation_int_part X = 0 := htop.1.2.1
  have a_lt_p := (C.S x').ap d'
  change (C.S x).δ d = (C.S x').δ d' at hδ
  rw [← hδ] at lift_zeros_mod_nilpotent a_lt_p ⊢
  have hR : ∀ g ∈ closure_set D ((C.S x).δ d) a (algebraMap K F z),
      ((C.S x).w d g = 0 ↔ (C.S x').w d' g = 0) ∧ valuation_int_part ((C.S x').w d' g) = -valuation_int_part ((C.S x).w d g) ∧
        log_cubed_bound ((C.S x').w d' g) = log_cubed_bound ((C.S x).w d g) - len * valuation_int_part ((C.S x).w d g) := by
    intro g hg
    have hm := homogeneous_component_preserved_under_move g hg
    exact ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], hm.1, hm.2.1⟩
  have h_e_le_m := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z) hz' ha
    (fun g hg => (homogeneous_component_preserved_under_move g hg).2.2)
  have h_module_ext := hC K F D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
    (valuation_weight_less_than_one (C.S x) d) ((C.S x).ap d) hz' ha
  have h_height_bound_14 := hC K F D ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (valuation_weight_less_than_one (C.S x') d') a_lt_p hz' ha
  obtain ⟨⟨s, hr, hz2, -⟩, hnb⟩ := h
  have hr' : def_valuation_family_main_theorem_9 D ((C.S x').w d') ((C.S x).δ d) (permuted_b a (algebraMap K F z) (i, s)) :=
    ((h_e_le_m.2 (i, s)).1).1 hr
  obtain ⟨hx1, -⟩ := (h_module_ext (i, s)).2 hr
  obtain ⟨j_inv_variant_div, n1_bound, -⟩ := (h_height_bound_14 (i, s)).2 hr'
  obtain ⟨g, hg, hxg, x_in_basic_open⟩ := h_e_le_m.1 _ (Or.inl rfl)
  have hX2 : valuation_int_part (X ^ 2) = 0 := by rw [(valuation_additive_on_power_valuation_edge_propagation hX 2).2, h_subset_orbit]; simp
  have h_weight_eq_4 : (C.S x).w d g = X ^ 2 := by rw [← hxg, hx1]; exact hz2
  have weight_eq_2 : (C.S x').w d' g = (C.S x).w d g :=
    valuation_zero_implies_equal (hR g hg).1 (hR g hg).2.1 (hR g hg).2.2 (by rw [h_weight_eq_4]; exact hX2)
  refine ⟨⟨s, hr', ?_, ?_⟩, ?_⟩
  · change def_valuation_family_main_theorem_10 D _ _ (permuted_b a (algebraMap K F z) (i, s)) = X ^ 2
    rw [← j_inv_variant_div, x_in_basic_open, weight_eq_2, h_weight_eq_4]
  · change conditional_bound_or_sup D _ _ (permuted_b a (algebraMap K F z) (i, s)) ≤ _
    rw [← n1_bound]
    exact lift_zeros_mod_nilpotent
  · rcases hnb with hnb | hnb
    · left
      have hq := (h_e_le_m.2 (i, false)).2.2
      have hs : permuted_b a (algebraMap K F z) (i, false) = flat_case_split (algebraMap K F z) i a := by
        simp [permuted_b, conditional_swap]
      rw [hs] at hq
      obtain ⟨g1, hg1, e1, h_finrank_sum_eq⟩ := hq _ (Or.inr (Or.inr (Or.inr rfl)))
      obtain ⟨g2, hg2, e2, finrank_dual_sum⟩ := hq _ (Or.inr (Or.inl rfl))
      have h1 := hR g1 (mem_20_implies_mem_200 hg1)
      have h2 := hR g2 (mem_20_implies_mem_200 hg2)
      rw [h_finrank_sum_eq, finrank_dual_sum]
      exact power_preserves_valuation_shift (n := 8) (by norm_num) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
        (by rw [← e1, ← e2]; exact hnb)
    · right
      have hm : def_valuation_family_main_theorem_3 D ((C.S x).δ d) (flat_case_split (algebraMap K F z) i a) ∈
          closure_set D ((C.S x).δ d) a (algebraMap K F z) :=
        membership_in_truncated_list (by norm_num) (derivation_preserves_transformed_element D _ a _ i)
      rw [valuation_zero_implies_equal (hR _ hm).1 (hR _ hm).2.1 (hR _ hm).2.2 (by rw [hnb]; exact h_subset_orbit)]
      exact hnb

theorem first_component_of_lex_decomposition (u : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold log_cubed_bound
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem second_component_negated_of_lex_decomposition (u : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero]
  rfl

theorem valuation_of_one_is_zero_valuation_edge_propagation : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, first_component_of_lex_decomposition, second_component_negated_of_lex_decomposition]
  exact ⟨rfl, neg_zero⟩

theorem valuation_is_additive_on_product {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, first_component_of_lex_decomposition, first_component_of_lex_decomposition, first_component_of_lex_decomposition,
    second_component_negated_of_lex_decomposition, second_component_negated_of_lex_decomposition, second_component_negated_of_lex_decomposition]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem valuation_is_subtractive_on_quotient {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x / y) = log_cubed_bound x - log_cubed_bound y ∧ valuation_int_part (x / y) = valuation_int_part x - valuation_int_part y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div, first_component_of_lex_decomposition, first_component_of_lex_decomposition, first_component_of_lex_decomposition,
    second_component_negated_of_lex_decomposition, second_component_negated_of_lex_decomposition, second_component_negated_of_lex_decomposition]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 - (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem valuation_scales_on_power {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    log_cubed_bound (x ^ n) = n * log_cubed_bound x ∧ valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact valuation_of_one_is_zero_valuation_edge_propagation
  | succ n ih =>
    rw [pow_succ, (valuation_is_additive_on_product (pow_ne_zero _ hx) hx).1,
      (valuation_is_additive_on_product (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem valuation_monotone_valuation_edge_propagation {x y : Γ} (hx : x ≠ 0) (hxy : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr hx) hxy).ne'
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [first_component_of_lex_decomposition, first_component_of_lex_decomposition]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))

theorem valuation_of_8th_root_of_minus_one_is_one_valuation_edge_propagation {F : Type} [Field F] (v : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : v ζ = 1 := by
  have z_sub_x_ne_zero : v ζ ^ 8 = 1 := by rw [← v.map_pow, hz, v.map_neg, v.map_one]
  have h0 : v ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at z_sub_x_ne_zero
    exact zero_ne_one z_sub_x_ne_zero
  have hp := valuation_scales_on_power h0 8
  rw [z_sub_x_ne_zero, valuation_of_one_is_zero_valuation_edge_propagation.1, valuation_of_one_is_zero_valuation_edge_propagation.2] at hp
  apply valuation_pair_injectivity h0 one_ne_zero
  · rw [valuation_of_one_is_zero_valuation_edge_propagation.1]
    have := hp.1
    push_cast at this
    linarith
  · rw [valuation_of_one_is_zero_valuation_edge_propagation.2]
    have := hp.2
    push_cast at this
    omega

theorem max_valuation_respects_equivalence {x y x' y' : Γ} (hx : log_cubed_bound x = log_cubed_bound x' ∧ (x = 0 ↔ x' = 0))
    (hy : log_cubed_bound y = log_cubed_bound y' ∧ (y = 0 ↔ y' = 0)) :
    log_cubed_bound (max x y) = log_cubed_bound (max x' y') ∧ (max x y = 0 ↔ max x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have k_nonneg : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_coeff_eq_9 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : max x y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left x y)).ne'
  have hm' : max x' y' ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr k_nonneg) (le_max_left x' y')).ne'
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    exact hy.1
  · rw [max_eq_right h, max_eq_left h']
    have := valuation_monotone_valuation_edge_propagation h0 h
    have := valuation_monotone_valuation_edge_propagation h_coeff_eq_9 h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_right h']
    have := valuation_monotone_valuation_edge_propagation h1 h
    have := valuation_monotone_valuation_edge_propagation k_nonneg h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_left h']
    exact hx.1

theorem min_valuation_respects_equivalence {x y x' y' : Γ} (hx : log_cubed_bound x = log_cubed_bound x' ∧ (x = 0 ↔ x' = 0))
    (hy : log_cubed_bound y = log_cubed_bound y' ∧ (y = 0 ↔ y' = 0)) :
    log_cubed_bound (min x y) = log_cubed_bound (min x' y') ∧ (min x y = 0 ↔ min x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, min_eq_left zero_le, min_eq_left zero_le]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, min_eq_right zero_le, min_eq_right zero_le]
    exact ⟨rfl, Iff.rfl⟩
  have k_nonneg : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_coeff_eq_9 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : min x y ≠ 0 := by rcases min_choice x y with h | h <;> rw [h] <;> assumption
  have hm' : min x' y' ≠ 0 := by rcases min_choice x' y' with h | h <;> rw [h] <;> assumption
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [min_eq_left h, min_eq_left h']
    exact hx.1
  · rw [min_eq_left h, min_eq_right h']
    have := valuation_monotone_valuation_edge_propagation h0 h
    have := valuation_monotone_valuation_edge_propagation h_coeff_eq_9 h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_left h']
    have := valuation_monotone_valuation_edge_propagation h1 h
    have := valuation_monotone_valuation_edge_propagation k_nonneg h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_right h']
    exact hy.1

theorem product_valuation_respects_equivalence {x y x' y' : Γ} (hx : log_cubed_bound x = log_cubed_bound x' ∧ (x = 0 ↔ x' = 0))
    (hy : log_cubed_bound y = log_cubed_bound y' ∧ (y = 0 ↔ y' = 0)) :
    log_cubed_bound (x * y) = log_cubed_bound (x' * y') ∧ (x * y = 0 ↔ x' * y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_mul, zero_mul]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, mul_zero, mul_zero]
    exact ⟨rfl, Iff.rfl⟩
  have k_nonneg : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_coeff_eq_9 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero k_nonneg h_coeff_eq_9)⟩
  rw [(valuation_is_additive_on_product h0 h1).1, (valuation_is_additive_on_product k_nonneg h_coeff_eq_9).1, hx.1, hy.1]

theorem quotient_valuation_respects_equivalence {x y x' y' : Γ} (hx : log_cubed_bound x = log_cubed_bound x' ∧ (x = 0 ↔ x' = 0))
    (hy : log_cubed_bound y = log_cubed_bound y' ∧ (y = 0 ↔ y' = 0)) :
    log_cubed_bound (x / y) = log_cubed_bound (x' / y') ∧ (x / y = 0 ↔ x' / y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_div, zero_div]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, div_zero, div_zero]
    exact ⟨rfl, Iff.rfl⟩
  have k_nonneg : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h_coeff_eq_9 : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (div_ne_zero h0 h1) (div_ne_zero k_nonneg h_coeff_eq_9)⟩
  rw [(valuation_is_subtractive_on_quotient h0 h1).1, (valuation_is_subtractive_on_quotient k_nonneg h_coeff_eq_9).1, hx.1, hy.1]

theorem norm_pow_eq_norm_and_zero_iff {x x' : Γ} (hx : log_cubed_bound x = log_cubed_bound x' ∧ (x = 0 ↔ x' = 0)) (n : ℕ) :
    log_cubed_bound (x ^ n) = log_cubed_bound (x' ^ n) ∧ (x ^ n = 0 ↔ x' ^ n = 0) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨rfl, Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact product_valuation_respects_equivalence ih hx

theorem norm_sup_eq_norm_and_zero_iff {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, log_cubed_bound (f i) = log_cubed_bound (f' i) ∧ (f i = 0 ↔ f' i = 0)) :
    log_cubed_bound (s.sup f) = log_cubed_bound (s.sup f') ∧ (s.sup f = 0 ↔ s.sup f' = 0) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨rfl, Iff.rfl⟩
  · intro i s _ ih
    rw [Finset.sup_insert, Finset.sup_insert]
    exact max_valuation_respects_equivalence (h i) ih

theorem norm_eq_for_norm_eq_valuations_2 {F : Type} [Field F] (v v' : Valuation F Γ)
    (boolean_component_weight : ∀ g, log_cubed_bound (v g) = log_cubed_bound (v' g)) (b : Fin 4 → F) :
    log_cubed_bound (min_pair_ratio v b) = log_cubed_bound (min_pair_ratio v' b) ∧ (min_pair_ratio v b = 0 ↔ min_pair_ratio v' b = 0) := by
  have hg : ∀ g, log_cubed_bound (v g) = log_cubed_bound (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨boolean_component_weight g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold min_pair_ratio norm_sup
  exact quotient_valuation_respects_equivalence (min_valuation_respects_equivalence (max_valuation_respects_equivalence (hg _) (hg _))
    (max_valuation_respects_equivalence (hg _) (hg _))) (norm_sup_eq_norm_and_zero_iff _ _ _ fun i => hg (b i))

theorem norm_eq_for_norm_eq_valuations {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (boolean_component_weight : ∀ g, log_cubed_bound (v g) = log_cubed_bound (v' g)) (b : Fin 4 → F) :
    log_cubed_bound (pair_sup D v b) = log_cubed_bound (pair_sup D v' b) ∧ (pair_sup D v b = 0 ↔ pair_sup D v' b = 0) := by
  have hg : ∀ g, log_cubed_bound (v g) = log_cubed_bound (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨boolean_component_weight g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold pair_sup norm_sup
  exact quotient_valuation_respects_equivalence (norm_sup_eq_norm_and_zero_iff _ _ _ fun q => hg _)
    (norm_pow_eq_norm_and_zero_iff (norm_sup_eq_norm_and_zero_iff _ _ _ fun i => hg (b i)) 2)

theorem ne_zero_of_nonzero_entries_2 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : norm_sup v b ≠ 0 := by
  unfold norm_sup
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0)))
    (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ 0))).ne'

theorem ne_zero_of_nonzero_entries {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : min_pair_ratio v b ≠ 0 := by
  unfold min_pair_ratio
  refine div_ne_zero ?_ (ne_zero_of_nonzero_entries_2 v b hb)
  rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h]
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0))) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 2))) (le_max_left _ _)).ne'

theorem ne_zero_under_condition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ha : bounded_height_framework.valuation_family_main_theorem.sub_equiv_inductive D a) : pair_sup D v a ≠ 0 := by
  unfold pair_sup
  refine div_ne_zero ?_ (pow_ne_zero _ (ne_zero_of_nonzero_entries_2 v a ha.ne))
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (ha.coprime_quadruple_derivative_nonzero 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (0, 1)))).ne'

theorem invariant_under_scaling_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, v (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) : pair_sup D v b = pair_sup D v a := by
  have intertwining_structured_decomposition_partition_3 : ∀ i j, v (pairwise_wronskian D b i j) = v (pairwise_wronskian D a (σ i) (σ j)) := by
    intro i j
    have h : pairwise_wronskian D b i j = algebraMap K F (c i) * algebraMap K F (c j) * pairwise_wronskian D a (σ i) (σ j) := by
      unfold pairwise_wronskian
      rw [hb i, hb j, Derivation.leibniz, Derivation.leibniz, D.map_algebraMap, D.map_algebraMap]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    rw [h, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hn : norm_sup v b = norm_sup v a := by
    unfold norm_sup
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      show v (b i) ≤ _
      rw [hb i, map_mul, hc, one_mul]
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro i _
      show v (a i) ≤ _
      have h1 : v (a i) = v (b (σ.symm i)) := by
        rw [hb, map_mul, hc, one_mul, Equiv.apply_symm_apply]
      rw [h1]
      exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ _)
  unfold pair_sup
  rw [hn]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    show v (pairwise_wronskian D b q.1 q.2) ≤ _
    rw [intertwining_structured_decomposition_partition_3]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le
    intro q _
    show v (pairwise_wronskian D a q.1 q.2) ≤ _
    have h1 : v (pairwise_wronskian D a q.1 q.2) = v (pairwise_wronskian D b (σ.symm q.1) (σ.symm q.2)) := by
      rw [intertwining_structured_decomposition_partition_3, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h1]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))

theorem decomposition_valuation_edge_propagation {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (i : Fin 3) : ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K),
      (∀ j, c j = 1 ∨ c j = z) ∧
        ∀ j, flat_case_split (algebraMap K F z) i a j = algebraMap K F (c j) * a (σ j) := by
  fin_cases i
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    simp [flat_case_split]
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    fin_cases j <;> simp [flat_case_split, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, z, 1, z], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp
    · fin_cases j <;> simp [flat_case_split, Equiv.swap_apply_of_ne_of_ne]

theorem invariant_under_valuation_edge_propagation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (i : Fin 3) : pair_sup D v (flat_case_split (algebraMap K F z) i a) = pair_sup D v a := by
  have boolean_component_weight : v (algebraMap K F z) = 1 :=
    valuation_of_8th_root_of_minus_one_is_one_valuation_edge_propagation v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, c, hc, hb⟩ := decomposition_valuation_edge_propagation a z i
  refine invariant_under_scaling_perm D v a _ σ c (fun j => ?_) hb
  rcases hc j with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact boolean_component_weight

theorem preserves_nonzero_valuation_edge_propagation {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : ∀ j, a j ≠ 0) (i : Fin 3) :
    ∀ j, flat_case_split (algebraMap K F z) i a j ≠ 0 := by
  have norm_nonneg_z : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  obtain ⟨σ, c, hc, hb⟩ := decomposition_valuation_edge_propagation a z i
  intro j
  rw [hb j]
  refine mul_ne_zero ?_ (ha _)
  rcases hc j with h | h <;> rw [h]
  · rw [map_one]
    exact one_ne_zero
  · exact (map_ne_zero (algebraMap K F)).mpr norm_nonneg_z

theorem membership_20_implies_200 {F : Type} [Field F] (L : List F) {g : F} (h : g ∈ bounded_integer_span_derivation_valuation_complex 20 L) :
    g ∈ bounded_integer_span_derivation_valuation_complex 200 L := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, fun i => (he i).trans (by norm_num), rfl⟩

theorem valuation_norm_difference_on_set {F : Type} [Field F] (v v' : Valuation F Γ) (T : Set F) (len : ℝ)
    (hT : ∀ g ∈ T, log_cubed_bound (v' g) = log_cubed_bound (v g) - len * valuation_int_part (v g))
    (f : Valuation F Γ → Γ) (hf : ∃ g ∈ T, f v = v g ∧ f v' = v' g) :
    log_cubed_bound (f v') = log_cubed_bound (f v) - len * valuation_int_part (f v) := by
  obtain ⟨g, hg, h1, h2⟩ := hf
  rw [h1, h2]
  exact hT g hg

theorem edge_norm_difference_bound (hE : valuation_comparison_property) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => closure_set D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ ∀ i : Fin 3,
      log_cubed_bound (min_pair_ratio (C.S x').base_valuation (flat_case_split (algebraMap K F z) i a) * pair_sup D (C.S x').base_valuation a) =
        log_cubed_bound (min_pair_ratio (C.S x).base_valuation (flat_case_split (algebraMap K F z) i a) * pair_sup D (C.S x).base_valuation a) -
          len * valuation_int_part (min_pair_ratio ((C.S x).w d) (flat_case_split (algebraMap K F z) i a) * pair_sup D ((C.S x).w d) a) ∧
      log_cubed_bound (transition_coefficient_ratio D (C.S x').base_valuation (flat_case_split (algebraMap K F z) i a)) =
        log_cubed_bound (transition_coefficient_ratio D (C.S x).base_valuation (flat_case_split (algebraMap K F z) i a)) -
          len * valuation_int_part (transition_coefficient_ratio D ((C.S x).w d) (flat_case_split (algebraMap K F z) i a)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨-, len, hlen, h_edge_surj⟩ := C.edge _ _ he
  have hT : ∀ g ∈ bounded_height_framework.valuation_family_main_theorem.closure_set D ((C.S x).δ d) a (algebraMap K F z),
      valuation_int_part ((C.S x').w d' g) = -valuation_int_part ((C.S x).w d g) ∧
        log_cubed_bound ((C.S x').w d' g) = log_cubed_bound ((C.S x).w d g) - len * valuation_int_part ((C.S x).w d g) ∧
        ((C.S x).w d g ≤ 1 ↔ (C.S x').w d' g ≤ 1) := h_edge_surj
  obtain ⟨fourier_parity, implies_euclidean_plane⟩ := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg => (hT g hg).2.2)
  have hT' : ∀ g ∈ bounded_height_framework.valuation_family_main_theorem.closure_set D ((C.S x).δ d) a (algebraMap K F z),
      log_cubed_bound ((C.S x').w d' g) = log_cubed_bound ((C.S x).w d g) - len * valuation_int_part ((C.S x).w d g) :=
    fun g hg => (hT g hg).2.1
  have hep := valuation_norm_difference_on_set _ _ _ len hT' (fun v => pair_sup D v a)
    (fourier_parity _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  refine ⟨len, hlen, fun i => ?_⟩
  obtain ⟨-, -, hq⟩ := implies_euclidean_plane (i, false)
  obtain ⟨g, hg, h1, h2⟩ := hq _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have eval2_homogeneous_scaling_compatible_embedding_lifting := valuation_norm_difference_on_set _ _ _ len hT' (fun v => min_pair_ratio v (flat_case_split (algebraMap K F z) i a))
    ⟨g, membership_20_implies_200 _ hg, h1, h2⟩
  have hb := preserves_nonzero_valuation_edge_propagation a z hz ha.ne i
  have hs0 : ∀ v : Valuation F Γ, min_pair_ratio v (flat_case_split (algebraMap K F z) i a) ≠ 0 :=
    fun v => ne_zero_of_nonzero_entries v _ hb
  have he0 : ∀ v : Valuation F Γ, pair_sup D v a ≠ 0 := fun v => ne_zero_under_condition D v a ha
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ (y : C.V) (e : (C.S y).Dir),
      log_cubed_bound (min_pair_ratio (C.S y).base_valuation (flat_case_split (algebraMap K F z) i a)) =
                       log_cubed_bound (min_pair_ratio ((C.S y).w e) (flat_case_split (algebraMap K F z) i a)) ∧
        log_cubed_bound (pair_sup D (C.S y).base_valuation a) = log_cubed_bound (pair_sup D ((C.S y).w e) a) := fun y e =>
    ⟨(norm_eq_for_norm_eq_valuations_2 _ _ (fun g => ((C.S y).size e g).symm) _).1,
      (norm_eq_for_norm_eq_valuations D _ _ (fun g => ((C.S y).size e g).symm) a).1⟩
  obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm⟩ := log_height_upper_bound_height_bounds_and_monotonicity x d
  obtain ⟨product_le_c_m_sq_one_le_cm_sym, scaled_product_le_c_m_sq_c_le_one⟩ := log_height_upper_bound_height_bounds_and_monotonicity x' d'
  unfold transition_coefficient_ratio
  rw [invariant_under_valuation_edge_propagation D _ a z hz i, invariant_under_valuation_edge_propagation D _ a z hz i,
    invariant_under_valuation_edge_propagation D _ a z hz i]
  rw [(valuation_is_additive_on_product (hs0 _) (he0 _)).1, (valuation_is_additive_on_product (hs0 _) (he0 _)).1,
    (valuation_is_additive_on_product (hs0 _) (he0 _)).2, (valuation_is_subtractive_on_quotient (he0 _) (hs0 _)).1,
    (valuation_is_subtractive_on_quotient (he0 _) (hs0 _)).1, (valuation_is_subtractive_on_quotient (he0 _) (hs0 _)).2]
  push_cast
  constructor
  · rw [mul_add]
    linarith
  · rw [mul_sub]
    linarith

theorem zero_eq_zero_valuation_edge_propagation : valuation_int_part (0 : Γ) = 0 := by
  unfold valuation_int_part
  simp

theorem inv_eq_neg (x : Γ) : valuation_int_part x⁻¹ = -valuation_int_part x := by
  by_cases hx : x = 0
  · subst hx
    simp [zero_eq_zero_valuation_edge_propagation]
  · obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    rw [← WithZero.coe_inv]
    unfold valuation_int_part
    rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
    simp only [WithZero.unzero_coe, toAdd_inv]
    rfl

theorem valuation_of_mul_eq_zero_or_add (x y : Γ) : valuation_int_part (x * y) = 0 ∨ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  by_cases hx : x = 0
  · left
    subst hx
    simp [zero_eq_zero_valuation_edge_propagation]
  by_cases hy : y = 0
  · left
    subst hy
    simp [zero_eq_zero_valuation_edge_propagation]
  right
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd g)).2 + (ofLex (Multiplicative.toAdd h)).2) = _
  ring

theorem valuation_of_div_eq_zero_or_sub (x y : Γ) : valuation_int_part (x / y) = 0 ∨ valuation_int_part (x / y) = valuation_int_part x - valuation_int_part y := by
  rw [div_eq_mul_inv]
  rcases valuation_of_mul_eq_zero_or_add x y⁻¹ with h | h
  · exact Or.inl h
  · right
    rw [h, inv_eq_neg]
    ring

theorem valuation_of_max_eq_one_of_two (x y : Γ) : valuation_int_part (max x y) = valuation_int_part x ∨ valuation_int_part (max x y) = valuation_int_part y := by
  rcases max_choice x y with h | h <;> simp [h]

theorem valuation_of_min_eq_one_of_two (x y : Γ) : valuation_int_part (min x y) = valuation_int_part x ∨ valuation_int_part (min x y) = valuation_int_part y := by
  rcases min_choice x y with h | h <;> simp [h]

theorem valuation_of_sup_eq_zero {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Γ)
    (h : ∀ i, valuation_int_part (f i) = 0) : valuation_int_part (Finset.univ.sup f) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]
  exact h i

theorem valuation_of_8th_root_of_minus_one_valuation_edge_propagation {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have z_sub_x_ne_zero : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · have := pow_lt_one₀ (zero_le : (0 : Γ) ≤ w ζ) h1 (n := 8) (by norm_num)
    rw [z_sub_x_ne_zero] at this
    exact absurd this (lt_irrefl 1)
  · exact h1
  · have := one_lt_pow₀ h1 (n := 8) (by norm_num)
    rw [z_sub_x_ne_zero] at this
    exact absurd this (lt_irrefl 1)

theorem exists_permutation_coefficients_for_transform {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F), (∀ j, flat_case_split ζ i a j = c j * a (σ j)) ∧
      ∀ j, c j = 1 ∨ c j = ζ := by
  fin_cases i
  · exact ⟨Equiv.refl _, fun _ => 1, fun j => by simp [flat_case_split], fun _ => Or.inl rfl⟩
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun j => ?_, fun _ => Or.inl rfl⟩
    fin_cases j <;> simp [flat_case_split, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, ζ, 1, ζ], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp [flat_case_split, Equiv.swap_apply_of_ne_of_ne]
    · fin_cases j <;> simp

theorem invariants_under_permutation_coefficient_transform {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F)
    (hb : ∀ j, b j = c j * a (σ j)) (hc : ∀ j, w (c j) = 1 ∧ D (c j) = 0) :
    norm_sup w b = norm_sup w a ∧ pair_sup D w b = pair_sup D w a := by
  have hw : ∀ j, w (b j) = w (a (σ j)) := fun j => by rw [hb, map_mul, (hc j).1, one_mul]
  have intertwining_structured_decomposition_partition_3 : ∀ p q, w (pairwise_wronskian D b p q) = w (pairwise_wronskian D a (σ p) (σ q)) := by
    intro p q
    have : pairwise_wronskian D b p q = c p * c q * pairwise_wronskian D a (σ p) (σ q) := by
      simp only [pairwise_wronskian, hb, Derivation.leibniz, (hc p).2, (hc q).2, smul_eq_mul]
      ring
    rw [this, map_mul, map_mul, (hc p).1, (hc q).1, one_mul, one_mul]
  have hn : norm_sup w b = norm_sup w a := by
    unfold norm_sup
    apply le_antisymm
    · exact Finset.sup_le fun j _ => (hw j).symm ▸
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ j))
    · refine Finset.sup_le fun j _ => ?_
      have := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ (σ.symm j))
      simpa [hw] using this
  refine ⟨hn, ?_⟩
  unfold pair_sup
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (intertwining_structured_decomposition_partition_3 q.1 q.2).symm ▸
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))
    simpa [intertwining_structured_decomposition_partition_3] using this

theorem as_min_of_two_expressions {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : min_pair_ratio w b = min (term_qmmesj w b) (term_qmmesj w (swap_last_two b)) := by
  have hn : norm_sup w (swap_last_two b) = norm_sup w b :=
    (invariants_under_permutation_coefficient_transform D w b (swap_last_two b) ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) (fun _ => 1)
      (fun j => by fin_cases j <;> simp [swap_last_two, Equiv.swap_apply_of_ne_of_ne])
      (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)).1
  have hmono : Monotone fun x : Γ => x / norm_sup w b := fun x y hxy => by
    simp only [div_eq_mul_inv]
    rw [mul_comm x, mul_comm y]
    exact mul_le_mul_right hxy _
  unfold min_pair_ratio term_qmmesj
  rw [hn]
  simpa [swap_last_two] using hmono.map_min

theorem nonnegativity_of_valuation_products (hF : choice_nonneg_valuation) (hN : choice_nonneg_extended) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (B : Set F) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (hm : max_valuation_uniform K a)
    (hb : le_base D a ⊆ B) (d : S.Dir)
    (hd : S.independent_pair_structure B d ∨ ∃ n : ℤ, 0 ≤ n ∧ S.punctured_disk_root_topology (closure_set D (S.δ d) a (algebraMap K F z)) n d) (i : Fin 3) :
    0 ≤ valuation_int_part (min_pair_ratio (S.w d) (flat_case_split (algebraMap K F z) i a) * pair_sup D (S.w d) a) ∧
      0 ≤ valuation_int_part (transition_coefficient_ratio D (S.w d) (flat_case_split (algebraMap K F z) i a)) := by
  have z_pow_eight_eq_neg_one : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := valuation_of_8th_root_of_minus_one_valuation_edge_propagation _ _ z_pow_eight_eq_neg_one
  have aeval_ne_zero_2 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  obtain ⟨σ, c, weighted_monomial_function, hc⟩ := exists_permutation_coefficients_for_transform (algebraMap K F z) a i
  have hc' : ∀ j, S.w d (c j) = 1 ∧ D (c j) = 0 := fun j => by
    rcases hc j with h | h <;> rw [h]
    · exact ⟨map_one _, D.map_one_eq_zero⟩
    · exact ⟨hζ, aeval_ne_zero_2⟩
  have dg_deg_bot_eq := invariants_under_permutation_coefficient_transform D (S.w d) a _ σ c weighted_monomial_function hc'
  have key : valuation_int_part (min_pair_ratio (S.w d) (flat_case_split (algebraMap K F z) i a)) = 0 ∧ 0 ≤ valuation_int_part (pair_sup D (S.w d) a) := by
    rcases hd with h_generic | ⟨n, hn, multi_index_state_construction⟩
    · have h := (hF K F D S a z 1 hz ha d B hb h_generic).2.2
      have haj : ∀ j, valuation_int_part (S.w d (a j)) = 0 := fun j => h _ ⟨j, j, Or.inl rfl⟩
      have h_filter_cond : ∀ j, valuation_int_part (S.w d (flat_case_split (algebraMap K F z) i a j)) = 0 := fun j => by
        rw [weighted_monomial_function j, map_mul, (hc' j).1, one_mul]
        exact haj _
      have hnA : valuation_int_part (norm_sup (S.w d) a) = 0 := valuation_of_sup_eq_zero _ haj
      have norm_sup_sq_pos : valuation_int_part (norm_sup (S.w d) a ^ 2) = 0 := by
        rw [pow_two]
        rcases valuation_of_mul_eq_zero_or_add (norm_sup (S.w d) a) (norm_sup (S.w d) a) with h1 | h1 <;> omega
      constructor
      · unfold min_pair_ratio
        rw [dg_deg_bot_eq.1]
        have hm : valuation_int_part (min (max (S.w d (flat_case_split (algebraMap K F z) i a 0))
            (S.w d (flat_case_split (algebraMap K F z) i a 1))) (max (S.w d (flat_case_split (algebraMap K F z) i a 2))
            (S.w d (flat_case_split (algebraMap K F z) i a 3)))) = 0 := by
          rcases valuation_of_min_eq_one_of_two (max (S.w d (flat_case_split (algebraMap K F z) i a 0))
            (S.w d (flat_case_split (algebraMap K F z) i a 1))) (max (S.w d (flat_case_split (algebraMap K F z) i a 2))
            (S.w d (flat_case_split (algebraMap K F z) i a 3))) with h1 | h1 <;> rw [h1]
          · rcases valuation_of_max_eq_one_of_two (S.w d (flat_case_split (algebraMap K F z) i a 0))
              (S.w d (flat_case_split (algebraMap K F z) i a 1)) with h2 | h2 <;> rw [h2] <;> exact h_filter_cond _
          · rcases valuation_of_max_eq_one_of_two (S.w d (flat_case_split (algebraMap K F z) i a 2))
              (S.w d (flat_case_split (algebraMap K F z) i a 3)) with h2 | h2 <;> rw [h2] <;> exact h_filter_cond _
        rcases valuation_of_div_eq_zero_or_sub _ (norm_sup (S.w d) a) with h1 | h1 <;> omega
      · unfold pair_sup
        have hs : valuation_int_part (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2)) = 0 :=
          valuation_of_sup_eq_zero _ fun q => h _ ⟨q.1, q.2, Or.inr (Or.inr (Or.inr rfl))⟩
        rcases valuation_of_div_eq_zero_or_sub
          (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
          (norm_sup (S.w d) a ^ 2) with h1 | h1 <;> omega
    · have h := hN K F D S a z 1 hz ha hm d n hn multi_index_state_construction
      have h0 := (h.2.2.2 (i, false)).1
      have h1 := (h.2.2.2 (i, true)).1
      simp only [permuted_b, conditional_swap] at h0 h1
      refine ⟨?_, h.2.2.1⟩
      rw [as_min_of_two_expressions D]
      rcases valuation_of_min_eq_one_of_two (term_qmmesj (S.w d) (flat_case_split (algebraMap K F z) i a))
        (term_qmmesj (S.w d) (swap_last_two (flat_case_split (algebraMap K F z) i a))) with h2 | h2 <;> rw [h2]
      · exact h0
      · exact h1
  obtain ⟨hs, he⟩ := key
  unfold transition_coefficient_ratio
  rw [dg_deg_bot_eq.2]
  constructor
  · rcases valuation_of_mul_eq_zero_or_add (min_pair_ratio (S.w d) (flat_case_split (algebraMap K F z) i a)) (pair_sup D (S.w d) a)
      with h | h <;> omega
  · rcases valuation_of_div_eq_zero_or_sub (pair_sup D (S.w d) a) (min_pair_ratio (S.w d) (flat_case_split (algebraMap K F z) i a))
      with h | h <;> omega

theorem valuation_components_of_lex_ordered_group (m : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 ∧
      valuation_int_part (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  unfold log_cubed_bound valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp

theorem every_nonzero_element_is_lex_multiplicative {γ : Γ} (h : γ ≠ 0) :
    ∃ m : Multiplicative (ℝ ×ₗ ℤ), (m : Γ) = γ :=
  ⟨_, WithZero.coe_unzero h⟩

theorem nonzero_of_le_of_nonzero {γ γ' : Γ} (h : γ ≠ 0) (hle : γ ≤ γ') : γ' ≠ 0 := by
  rintro rfl
  exact h (le_antisymm hle zero_le)

theorem le_iff_lex_comparison {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ log_cubed_bound γ < log_cubed_bound γ' ∨ log_cubed_bound γ = log_cubed_bound γ' ∧ valuation_int_part γ' ≤ valuation_int_part γ := by
  obtain ⟨m, rfl⟩ := every_nonzero_element_is_lex_multiplicative h
  obtain ⟨m', rfl⟩ := every_nonzero_element_is_lex_multiplicative h'
  rw [(valuation_components_of_lex_ordered_group m).1, (valuation_components_of_lex_ordered_group m').1, (valuation_components_of_lex_ordered_group m).2,
    (valuation_components_of_lex_ordered_group m').2, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem le_implies_first_component_le {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    log_cubed_bound γ ≤ log_cubed_bound γ' := by
  rcases (le_iff_lex_comparison h h').1 hle with h1 | ⟨h1, -⟩
  · exact h1.le
  · exact h1.le

theorem valuation_additive_on_product_valuation_edge_propagation_3 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    log_cubed_bound (γ * γ') = log_cubed_bound γ + log_cubed_bound γ' ∧ valuation_int_part (γ * γ') = valuation_int_part γ + valuation_int_part γ' := by
  obtain ⟨m, rfl⟩ := every_nonzero_element_is_lex_multiplicative h
  obtain ⟨m', rfl⟩ := every_nonzero_element_is_lex_multiplicative h'
  rw [← WithZero.coe_mul, (valuation_components_of_lex_ordered_group _).1, (valuation_components_of_lex_ordered_group _).2,
    (valuation_components_of_lex_ordered_group m).1, (valuation_components_of_lex_ordered_group m).2, (valuation_components_of_lex_ordered_group m').1,
    (valuation_components_of_lex_ordered_group m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 + (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem valuation_div_subtraction_valuation_edge_propagation {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    log_cubed_bound (γ / γ') = log_cubed_bound γ - log_cubed_bound γ' ∧ valuation_int_part (γ / γ') = valuation_int_part γ - valuation_int_part γ' := by
  obtain ⟨m, rfl⟩ := every_nonzero_element_is_lex_multiplicative h
  obtain ⟨m', rfl⟩ := every_nonzero_element_is_lex_multiplicative h'
  rw [← WithZero.coe_div, (valuation_components_of_lex_ordered_group _).1, (valuation_components_of_lex_ordered_group _).2,
    (valuation_components_of_lex_ordered_group m).1, (valuation_components_of_lex_ordered_group m).2, (valuation_components_of_lex_ordered_group m').1,
    (valuation_components_of_lex_ordered_group m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 - (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem valuation_max_preserves_max {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (max x y) = max (log_cubed_bound x) (log_cubed_bound y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (le_implies_first_component_le hx hy h)]
  · rw [max_eq_left h, max_eq_left (le_implies_first_component_le hy hx h)]

theorem valuation_min_preserves_min {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (min x y) = min (log_cubed_bound x) (log_cubed_bound y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (le_implies_first_component_le hx hy h)]
  · rw [min_eq_right h, min_eq_right (le_implies_first_component_le hy hx h)]

theorem valuation_max_well_defined {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ log_cubed_bound y = log_cubed_bound y') :
    max x y ≠ 0 ∧ max x' y' ≠ 0 ∧ log_cubed_bound (max x y) = log_cubed_bound (max x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, reduction_coordinate_height_dichotomy⟩ := hy
  refine ⟨nonzero_of_le_of_nonzero h1 (le_max_left _ _), nonzero_of_le_of_nonzero h2 (le_max_left _ _), ?_⟩
  rw [valuation_max_preserves_max h1 h4, valuation_max_preserves_max h2 h5, h3, reduction_coordinate_height_dichotomy]

theorem valuation_min_well_defined {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ log_cubed_bound y = log_cubed_bound y') :
    min x y ≠ 0 ∧ min x' y' ≠ 0 ∧ log_cubed_bound (min x y) = log_cubed_bound (min x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, reduction_coordinate_height_dichotomy⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [valuation_min_preserves_min h1 h4, valuation_min_preserves_min h2 h5, h3, reduction_coordinate_height_dichotomy]

theorem valuation_div_well_defined {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ log_cubed_bound y = log_cubed_bound y') :
    x / y ≠ 0 ∧ x' / y' ≠ 0 ∧ log_cubed_bound (x / y) = log_cubed_bound (x' / y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, reduction_coordinate_height_dichotomy⟩ := hy
  refine ⟨div_ne_zero h1 h4, div_ne_zero h2 h5, ?_⟩
  rw [(valuation_div_subtraction_valuation_edge_propagation h1 h4).1, (valuation_div_subtraction_valuation_edge_propagation h2 h5).1, h3, reduction_coordinate_height_dichotomy]

theorem valuation_sq_well_defined {x x' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ log_cubed_bound x = log_cubed_bound x') :
    x ^ 2 ≠ 0 ∧ x' ^ 2 ≠ 0 ∧ log_cubed_bound (x ^ 2) = log_cubed_bound (x' ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨pow_ne_zero _ h1, pow_ne_zero _ h2, ?_⟩
  rw [pow_two, pow_two, (valuation_additive_on_product_valuation_edge_propagation_3 h1 h1).1, (valuation_additive_on_product_valuation_edge_propagation_3 h2 h2).1, h3]

theorem valuation_finset_sup_well_defined {F ι : Type} [Field F] (s : Finset ι) (u v : Valuation F Γ)
    (f : ι → F) (hs : ∀ g, log_cubed_bound (u g) = log_cubed_bound (v g)) (q0 : ι) (h0 : q0 ∈ s) (zero_character_bounded_denominator : f q0 ≠ 0) :
    (s.sup fun q => u (f q)) ≠ 0 ∧ (s.sup fun q => v (f q)) ≠ 0 ∧
      log_cubed_bound (s.sup fun q => u (f q)) = log_cubed_bound (s.sup fun q => v (f q)) := by
  have kernel_nonzero_3 : s.Nonempty := ⟨q0, h0⟩
  obtain ⟨q_bracket_bound, integral_valued_implies_bounded_denominator, e1⟩ := Finset.exists_mem_eq_sup s kernel_nonzero_3 fun q => u (f q)
  obtain ⟨pm_identity, norm_inv_two_rat_le_one, e2⟩ := Finset.exists_mem_eq_sup s kernel_nonzero_3 fun q => v (f q)
  have a1 : v (f q_bracket_bound) ≤ v (f pm_identity) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) integral_valued_implies_bounded_denominator
  have a2 : u (f pm_identity) ≤ u (f q_bracket_bound) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) norm_inv_two_rat_le_one
  have a3 : u (f q0) ≤ u (f q_bracket_bound) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) h0
  have a_le_t_minus_invR_times_J_with_Q : v (f q0) ≤ v (f pm_identity) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) h0
  have n1 : u (f q_bracket_bound) ≠ 0 := nonzero_of_le_of_nonzero ((u.ne_zero_iff).2 zero_character_bounded_denominator) a3
  have norm_of_two_eq_half : v (f pm_identity) ≠ 0 := nonzero_of_le_of_nonzero ((v.ne_zero_iff).2 zero_character_bounded_denominator) a_le_t_minus_invR_times_J_with_Q
  have h_self_of_nhds : v (f q_bracket_bound) ≠ 0 := (v.ne_zero_iff).2 ((u.ne_zero_iff).1 n1)
  have degree_bound_lower : u (f pm_identity) ≠ 0 := (u.ne_zero_iff).2 ((v.ne_zero_iff).1 norm_of_two_eq_half)
  rw [e1, e2]
  refine ⟨n1, norm_of_two_eq_half, le_antisymm ?_ ?_⟩
  · rw [hs]; exact le_implies_first_component_le h_self_of_nhds norm_of_two_eq_half a1
  · rw [← hs]; exact le_implies_first_component_le degree_bound_lower n1 a2

theorem valuation_finset_sup_zero {F ι : Type} [Field F] (s : Finset ι) (v : Valuation F Γ)
    (f : ι → F) (boolean_component_weight : ∀ g, valuation_int_part (v g) = 0) (kernel_nonzero_3 : s.Nonempty) :
    valuation_int_part (s.sup fun q => v (f q)) = 0 := by
  obtain ⟨q_bracket_bound, -, e1⟩ := Finset.exists_mem_eq_sup s kernel_nonzero_3 fun q => v (f q)
  rw [e1]
  exact boolean_component_weight _

theorem valuation_max_min_zero {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) :
    valuation_int_part (max x y) = 0 ∧ valuation_int_part (min x y) = 0 := by
  constructor
  · rcases max_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption

theorem valuation_div_zero_valuation_edge_propagation {x y : Γ} (hx : x ≠ 0 ∧ valuation_int_part x = 0) (hy : y ≠ 0 ∧ valuation_int_part y = 0) :
    x / y ≠ 0 ∧ valuation_int_part (x / y) = 0 := by
  refine ⟨div_ne_zero hx.1 hy.1, ?_⟩
  rw [(valuation_div_subtraction_valuation_edge_propagation hx.1 hy.1).2, hx.2, hy.2, sub_zero]

theorem valuation_sq_zero {x : Γ} (hx : x ≠ 0 ∧ valuation_int_part x = 0) : x ^ 2 ≠ 0 ∧ valuation_int_part (x ^ 2) = 0 := by
  refine ⟨pow_ne_zero _ hx.1, ?_⟩
  rw [pow_two, (valuation_additive_on_product_valuation_edge_propagation_3 hx.1 hx.1).2, hx.2, add_zero]

theorem derivation_valuation_well_defined {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u v : Valuation F Γ) (b : Fin 4 → F)
    (hs : ∀ g, log_cubed_bound (u g) = log_cubed_bound (v g)) (hb : ∀ k, b k ≠ 0) (hp : pairwise_wronskian D b 0 1 ≠ 0) :
    transition_coefficient_ratio D u b ≠ 0 ∧ transition_coefficient_ratio D v b ≠ 0 ∧ log_cubed_bound (transition_coefficient_ratio D u b) = log_cubed_bound (transition_coefficient_ratio D v b) := by
  have base : ∀ k, u (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ log_cubed_bound (u (b k)) = log_cubed_bound (v (b k)) :=
    fun k => ⟨(u.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), hs _⟩
  have hA : (Finset.univ.sup fun k : Fin 4 => u (b k)) ≠ 0 ∧
      (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      log_cubed_bound (Finset.univ.sup fun k : Fin 4 => u (b k)) =
        log_cubed_bound (Finset.univ.sup fun k : Fin 4 => v (b k)) :=
    valuation_finset_sup_well_defined Finset.univ u v b hs 0 (Finset.mem_univ _) (hb 0)
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (pairwise_wronskian D b q.1 q.2)) ≠ 0 ∧
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D b q.1 q.2)) ≠ 0 ∧
      log_cubed_bound (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (pairwise_wronskian D b q.1 q.2)) =
        log_cubed_bound (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D b q.1 q.2)) :=
    valuation_finset_sup_well_defined Finset.univ u v (fun q : Fin 4 × Fin 4 => pairwise_wronskian D b q.1 q.2) hs (0, 1)
      (Finset.mem_univ _) hp
  have hM := valuation_min_well_defined (valuation_max_well_defined (base 0) (base 1))
    (valuation_max_well_defined (base 2) (base 3))
  exact valuation_div_well_defined (valuation_div_well_defined hS (valuation_sq_well_defined hA))
    (valuation_div_well_defined hM hA)

theorem derivation_valuation_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (boolean_component_weight : ∀ g, valuation_int_part (v g) = 0)
    (hb : ∀ k, b k ≠ 0) (hp : pairwise_wronskian D b 0 1 ≠ 0) : valuation_int_part (transition_coefficient_ratio D v b) = 0 := by
  have hA : (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      valuation_int_part (Finset.univ.sup fun k : Fin 4 => v (b k)) = 0 :=
    ⟨(valuation_finset_sup_well_defined Finset.univ v v b (fun _ => rfl) 0 (Finset.mem_univ _) (hb 0)).1,
      valuation_finset_sup_zero Finset.univ v b boolean_component_weight Finset.univ_nonempty⟩
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D b q.1 q.2)) ≠ 0 ∧
      valuation_int_part (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D b q.1 q.2)) = 0 :=
    ⟨(valuation_finset_sup_well_defined Finset.univ v v (fun q : Fin 4 × Fin 4 => pairwise_wronskian D b q.1 q.2)
        (fun _ => rfl) (0, 1) (Finset.mem_univ _) hp).1,
      valuation_finset_sup_zero Finset.univ v (fun q : Fin 4 × Fin 4 => pairwise_wronskian D b q.1 q.2) boolean_component_weight
        Finset.univ_nonempty⟩
  have base : ∀ k, v (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ log_cubed_bound (v (b k)) = log_cubed_bound (v (b k)) :=
    fun k => ⟨(v.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), rfl⟩
  have hM : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 ∧
      valuation_int_part (min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3)))) = 0 :=
    ⟨(valuation_min_well_defined (valuation_max_well_defined (base 0) (base 1))
        (valuation_max_well_defined (base 2) (base 3))).1,
      (valuation_max_min_zero (valuation_max_min_zero (boolean_component_weight (b 0)) (boolean_component_weight (b 1))).1
        (valuation_max_min_zero (boolean_component_weight (b 2)) (boolean_component_weight (b 3))).1).2⟩
  exact (valuation_div_zero_valuation_edge_propagation (valuation_div_zero_valuation_edge_propagation hS (valuation_sq_zero hA))
    (valuation_div_zero_valuation_edge_propagation hM hA)).2

theorem derivation_swap_indices {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : sub_equiv_inductive D a) :
    sub_equiv_inductive D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨heq, kernel_nonzero_3, ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩, alg_hom_result⟩ := ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · show a 0 ^ 8 + a 3 ^ 8 = a 2 ^ 8 + a 1 ^ 8
    linear_combination heq
  · intro k
    fin_cases k
    exacts [kernel_nonzero_3 0, kernel_nonzero_3 2, kernel_nonzero_3 1, kernel_nonzero_3 3]
  · exact ⟨three_le_two_pow_I1, one_le_I1, one_le_Co_choice_cardinality_bounds_2⟩
  · intro r s hrs
    have hσ : Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
    have e : pairwise_wronskian D ![a 0, a 2, a 1, a 3] r s =
        pairwise_wronskian D a ((![0, 2, 1, 3] : Fin 4 → Fin 4) r) ((![0, 2, 1, 3] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> rfl
    rw [e]
    exact alg_hom_result _ _ (hσ.ne hrs)

theorem derivation_scale_by_root {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : sub_equiv_inductive D a) (ζ : F) (hζ : ζ ^ 8 = -1)
    (aeval_ne_zero_2 : D ζ = 0) : sub_equiv_inductive D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨heq, kernel_nonzero_3, ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩, alg_hom_result⟩ := ha
  have zeta_nonneg : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 = (ζ * a 3) ^ 8 + a 2 ^ 8
    linear_combination heq + (a 1 ^ 8 - a 3 ^ 8) * hζ
  · intro k
    fin_cases k
    exacts [kernel_nonzero_3 0, mul_ne_zero zeta_nonneg (kernel_nonzero_3 3), kernel_nonzero_3 2, mul_ne_zero zeta_nonneg (kernel_nonzero_3 1)]
  · show a 0 ^ 8 ≠ (ζ * a 3) ^ 8
    intro h
    apply one_le_Co_choice_cardinality_bounds_2
    linear_combination h + a 3 ^ 8 * hζ
  · exact three_le_two_pow_I1
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 ≠ 0
    intro h
    apply one_le_I1
    linear_combination h - a 1 ^ 8 * hζ
  · intro r s hrs
    have hσ : Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 4) := by decide
    have hc : ∀ r, (![1, ζ, 1, ζ] : Fin 4 → F) r ≠ 0 := by
      intro r
      fin_cases r
      exacts [one_ne_zero, zeta_nonneg, one_ne_zero, zeta_nonneg]
    have e : pairwise_wronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] r s =
        (![1, ζ, 1, ζ] : Fin 4 → F) r * (![1, ζ, 1, ζ] : Fin 4 → F) s *
          pairwise_wronskian D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) r) ((![0, 3, 2, 1] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> simp [pairwise_wronskian, Derivation.leibniz, aeval_ne_zero_2] <;> ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (hc r) (hc s)) (alg_hom_result _ _ (hσ.ne hrs))

theorem derivation_shift_preserves_property {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a)
    (i : Fin 3) : sub_equiv_inductive D (flat_case_split (algebraMap K F z) i a) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  fin_cases i
  · exact ha
  · exact derivation_swap_indices D a ha
  · exact derivation_scale_by_root D a ha _ hζ (D.map_algebraMap z)

theorem derivation_shift_valuation_extremal (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : sub_equiv_inductive D a) (i : Fin 3) :
    sub_equiv_inductive D (flat_case_split (algebraMap K F z) i a) ∧ transition_coefficient_ratio D S.base_valuation (flat_case_split (algebraMap K F z) i a) ≠ 0 ∧
      valuation_int_part (transition_coefficient_ratio D S.base_valuation (flat_case_split (algebraMap K F z) i a)) = 0 ∧
      ∀ d, 0 ≤ valuation_int_part (transition_coefficient_ratio D (S.w d) (flat_case_split (algebraMap K F z) i a)) →
        transition_coefficient_ratio D (S.w d) (flat_case_split (algebraMap K F z) i a) ≤ transition_coefficient_ratio D S.base_valuation (flat_case_split (algebraMap K F z) i a) := by
  have h_solution_exists := derivation_shift_preserves_property D a z hz ha i
  have hb := h_solution_exists.ne
  have hp := h_solution_exists.coprime_quadruple_derivative_nonzero 0 1 (by decide)
  have h0 := derivation_valuation_well_defined D S.base_valuation S.base_valuation _ (fun _ => rfl) hb hp
  have specialized_chart_implication := derivation_valuation_zero D S.base_valuation _ S.valuation_int_zero hb hp
  refine ⟨h_solution_exists, h0.1, specialized_chart_implication, fun d hd => ?_⟩
  obtain ⟨hn1, hn2, hl⟩ := derivation_valuation_well_defined D (S.w d) S.base_valuation _ (S.size d) hb hp
  exact (le_iff_lex_comparison hn1 hn2).2 (Or.inr ⟨hl, by rw [specialized_chart_implication]; exact hd⟩)

end valuation_edge_propagation

theorem valuation_edge_propagation : conclusion_from_choice_and_conditions := by
  intro hC hT hF hN h_e_le_m hE hO h_im_pos h_nu_in_lattice hSp K F _ _ _ _ _ D a z B C hz ha hm hb construction_bound
  obtain ⟨⟨witt_index_inl, norm_bound_exp⟩, X, ⟨x0, top_nonneg⟩, cubic_diophantine_bound_for_helper_fn⟩ := hE K F D a z B C hz ha hm hb construction_bound
  have hX : X ≠ 0 := top_nonneg.1.1
  have h_subset_orbit : valuation_int_part X = 0 := top_nonneg.1.2.1
  have step : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
      case_split_max_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Top (C.S x') a (algebraMap K F z) X :=
    fun x d x' d' he h => cubic_diophantine_bound_for_helper_fn x' (valuation_edge_propagation.edge_preserves_square_valuation hT h_e_le_m K F D a z B C hz ha X hX h_subset_orbit x x' d d' he h)
  refine ⟨X, hX, ?_⟩
  rcases valuation_edge_propagation.top_implies_disjunction_of_bounds hC K F D (C.S x0) a z X hz ha top_nonneg with hout | ⟨i, bound_case⟩
  · left
    have h_eval_zero_2 : ∀ x, main_conjunction_structure D (C.S x).base_valuation (C.S x).δ0 a (algebraMap K F z) X ∧ Top (C.S x) a (algebraMap K F z) X := by
      refine valuation_edge_propagation.complex_property_propagation C _ ?_ x0 ⟨hout, top_nonneg⟩
      rintro x d x' d' he ⟨hypothesis_2, htx⟩
      have specialized_chart_implication := hO K F D (C.S x) a z X hz ha htx hypothesis_2 d
      have ht' := step x d x' d' he specialized_chart_implication.2.1
      refine ⟨⟨?_, ht'.2.1, ht'.2.2.1⟩, ht'⟩
      rintro ⟨q, hq⟩
      obtain ⟨s, hs⟩ := ((hT K F D (C.S x') a z X hz ha).2 d').2.2 q.1 ⟨q.2, hq⟩
      exact specialized_chart_implication.1 ⟨(q.1, s), (valuation_edge_propagation.edge_preserves_valuation_comparison h_e_le_m K F D a z B C hz ha x x' d d' he (q.1, s)).2 hs⟩
    intro x d
    exact hO K F D (C.S x) a z X hz ha (h_eval_zero_2 x).2 (h_eval_zero_2 x).1 d
  · by_cases term_kkkmqk : normalization_structure D (C.S x0).base_valuation (C.S x0).δ0 (flat_case_split (algebraMap K F z) i a) X
    · right
      have homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ x, Flat (C.S x) (flat_case_split (algebraMap K F z) i a) X := by
        refine valuation_edge_propagation.complex_property_propagation C _ ?_ x0 (h_im_pos K F D (C.S x0) a z X hz ha top_nonneg i term_kkkmqk)
        intro x d x' d' he hfx
        have hfd := hfx.2.2.2 d
        have ht' := step x d x' d' he (valuation_edge_propagation.opaque_condition_implies_square hC K F D (C.S x) a z X hz ha i d hfd.1)
        have h_fderiv_eq := valuation_edge_propagation.valuation_propagates_along_edge hC h_e_le_m K F D a z B C hz ha X x x' d d' he ht' i hfd
        obtain ⟨s, hs, -, -⟩ := h_fderiv_eq.1
        have hz' := valuation_edge_propagation.predicate_implies_transformed_bound hC hT hO K F D (C.S x') a z X hz ha ht' i s d' hs
        have copy_2 : normalization_structure D (C.S x').base_valuation (C.S x').δ0 (flat_case_split (algebraMap K F z) i a) X := by
          by_contra hn
          exact (h_nu_in_lattice K F D (C.S x') a z X hz ha ht' i hz' hn).2.1 d' h_fderiv_eq
        exact h_im_pos K F D (C.S x') a z X hz ha ht' i copy_2
      have := C.finite
      have : Nonempty C.V := ⟨x0⟩
      obtain ⟨x1, hx1⟩ := Finite.exists_max fun x => log_cubed_bound (transition_coefficient_ratio D (C.S x).base_valuation (flat_case_split (algebraMap K F z) i a))
      generalize hL : transition_coefficient_ratio D (C.S x1).base_valuation (flat_case_split (algebraMap K F z) i a) = L at hx1
      have hmax : ∀ x, transition_coefficient_ratio D (C.S x).base_valuation (flat_case_split (algebraMap K F z) i a) = L → valuation_level_and_approximation (C.S x) (flat_case_split (algebraMap K F z) i a) L := by
        intro x hx
        obtain ⟨derivation_shift_extremal, -, -, hle⟩ := valuation_edge_propagation.derivation_shift_valuation_extremal K F D (C.S x) a z hz ha i
        have hst := hSp K F D (C.S x) (flat_case_split (algebraMap K F z) i a) z X hz derivation_shift_extremal (homogeneous_lift_valuation_coefficient_matrix_encoding x) (fun d => hle d (by
          rcases C.kinds x d with ⟨⟨x', d'⟩, he⟩ | hk | hk
          · obtain ⟨len, hlen, hI⟩ := valuation_edge_propagation.edge_norm_difference_bound h_e_le_m K F D a z B C hz ha x x' d d' he
            exact valuation_edge_propagation.integer_offset_nonneg hlen (hI i).2 (hx1 x') (by rw [hx])
          · exact (valuation_edge_propagation.nonnegativity_of_valuation_products hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).2
          · exact (valuation_edge_propagation.nonnegativity_of_valuation_products hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).2))
        rw [hx] at hst
        exact hst
      have hM : ∀ x, transition_coefficient_ratio D (C.S x).base_valuation (flat_case_split (algebraMap K F z) i a) = L := by
        refine valuation_edge_propagation.complex_property_propagation C _ ?_ x1 hL
        intro x d x' d' he hx
        have hst := hmax x hx
        obtain ⟨-, kernel_nonzero_3, specialized_chart_implication, -⟩ := valuation_edge_propagation.derivation_shift_valuation_extremal K F D (C.S x) a z hz ha i
        obtain ⟨-, hne', h_valuation_zero_4, -⟩ := valuation_edge_propagation.derivation_shift_valuation_extremal K F D (C.S x') a z hz ha i
        obtain ⟨len, -, hI⟩ := valuation_edge_propagation.edge_norm_difference_bound h_e_le_m K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).2
        have h2 : valuation_int_part (transition_coefficient_ratio D ((C.S x).w d) (flat_case_split (algebraMap K F z) i a)) = 0 := by
          rw [hst.2.1 d, ← hx]; exact specialized_chart_implication
        rw [h2] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [← hx]
        exact valuation_edge_propagation.valuation_pair_injectivity hne' kernel_nonzero_3 h1 (by rw [h_valuation_zero_4, specialized_chart_implication])
      exact ⟨i, L, fun x => ⟨homogeneous_lift_valuation_coefficient_matrix_encoding x, hmax x (hM x)⟩⟩
    · exfalso
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : C.V → ℝ, ∀ x,
          Φ x = log_cubed_bound (min_pair_ratio (C.S x).base_valuation (flat_case_split (algebraMap K F z) i a) * pair_sup D (C.S x).base_valuation a) := ⟨_, fun _ => rfl⟩
      obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : C.V → Prop, ∀ x, Z x ↔ (Top (C.S x) a (algebraMap K F z) X ∧
          exists_transformed_bound D (C.S x).base_valuation (C.S x).δ0 (flat_case_split (algebraMap K F z) i a) X ∧
          ¬ normalization_structure D (C.S x).base_valuation (C.S x).δ0 (flat_case_split (algebraMap K F z) i a) X) := ⟨_, fun _ => Iff.rfl⟩
      have hnext : ∀ x d x' d', Z x → C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
          case_split_max_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Z x' := by
        intro x d x' d' hx he hxi
        rw [morphism_evaluation_at_points] at hx
        have ht' := step x d x' d' he hxi
        obtain ⟨s, hs, -, -⟩ := hx.2.1
        obtain ⟨s', hs'⟩ := ((hT K F D (C.S x) a z X hz ha).2 d).2.2 i ⟨s, hs⟩
        have hr' := (valuation_edge_propagation.edge_preserves_valuation_comparison h_e_le_m K F D a z B C hz ha x x' d d' he (i, s')).1 hs'
        rw [morphism_evaluation_at_points]
        refine ⟨ht', valuation_edge_propagation.predicate_implies_transformed_bound hC hT hO K F D (C.S x') a z X hz ha ht' i s' d' hr', ?_⟩
        intro hf
        have hfl := h_im_pos K F D (C.S x') a z X hz ha ht' i hf
        have h_rk_apply := valuation_edge_propagation.valuation_propagates_along_edge hC h_e_le_m K F D a z B C hz ha X x' x d' d (C.symm _ _ he) hx.1 i
          (hfl.2.2.2 d')
        exact (h_nu_in_lattice K F D (C.S x) a z X hz ha hx.1 i hx.2.1 hx.2.2).2.1 d h_rk_apply
      have := C.finite
      obtain ⟨x1, h_max_image_3, hx1⟩ := Set.exists_max_image {x | Z x} Φ (Set.toFinite _)
        ⟨x0, (morphism_evaluation_at_points x0).2 ⟨top_nonneg, bound_case, term_kkkmqk⟩⟩
      have hM : ∀ x, Z x ∧ Φ x = Φ x1 := by
        refine valuation_edge_propagation.complex_property_propagation C _ ?_ x1 ⟨h_max_image_3, rfl⟩
        rintro x d x' d' he ⟨hx, h_diff_at⟩
        have hx' := (morphism_evaluation_at_points x).1 hx
        have h_ideal_membership := h_nu_in_lattice K F D (C.S x) a z X hz ha hx'.1 i hx'.2.1 hx'.2.2
        have hdir : ∀ d, case_split_max_value D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 →
            0 ≤ valuation_int_part (min_pair_ratio ((C.S x).w d) (flat_case_split (algebraMap K F z) i a) * pair_sup D ((C.S x).w d) a) := by
          intro d hd
          rcases C.kinds x d with ⟨⟨x'', d''⟩, coroot_commutes_with_other_e⟩ | hk | hk
          · have sum_coeff := hnext x d x'' d'' hx coroot_commutes_with_other_e hd
            obtain ⟨len, hlen, hI⟩ := valuation_edge_propagation.edge_norm_difference_bound h_e_le_m K F D a z B C hz ha x x'' d d'' coroot_commutes_with_other_e
            have h2 := hx1 x'' sum_coeff
            rw [hΦ, hΦ] at h2
            rw [hΦ, hΦ] at h_diff_at
            exact valuation_edge_propagation.integer_offset_nonneg hlen (hI i).1 h2 h_diff_at
          · exact (valuation_edge_propagation.nonnegativity_of_valuation_products hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).1
          · exact (valuation_edge_propagation.nonnegativity_of_valuation_products hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).1
        obtain ⟨hxi, h_dir_consequence⟩ := h_ideal_membership.2.2 hdir d
        refine ⟨hnext x d x' d' hx he hxi, ?_⟩
        obtain ⟨len, -, hI⟩ := valuation_edge_propagation.edge_norm_difference_bound h_e_le_m K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).1
        rw [h_dir_consequence] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [hΦ x', h1, ← hΦ x]
        exact h_diff_at
      have hxm := (morphism_evaluation_at_points witt_index_inl).1 (hM witt_index_inl).1
      exact (h_nu_in_lattice K F D (C.S witt_index_inl) a z X hz ha hxm.1 i hxm.2.1 hxm.2.2).1 norm_bound_exp

end bounded_height_framework.valuation_family_main_theorem
