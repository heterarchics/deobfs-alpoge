module

public import Proofs.nullstellensatz_polynomial_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties.cone_extension

open MvPolynomial Encodable bounded_height_framework.V.algebraic_independence_bounding

section section_name_19

lemma aeval_eq_of_agree_on_support {K : Type} [CommRing K] {s : Set ℕ} (ξ ζ : ℕ → K)
    (h : ∀ t ∈ s, ξ t = ζ t) (f : MvPolynomial ℕ ℤ) (hf : f ∈ supported ℤ s) :
    aeval ξ f = aeval ζ f := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    simp [h t ht]
  | algebraMap z => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

def index_shift_embedding_cone_extension (a n s b : ℕ) : Fin a ⊕ Fin n ⊕ Fin s → ℕ :=
  Sum.elim (fun i => (i : ℕ)) (Sum.elim (fun u => b + 2 * (u : ℕ)) fun v => b + 2 * (n + (v : ℕ)))

lemma index_shift_embedding_injective (a n s b : ℕ) (hb : a ≤ b) :
    Function.Injective (index_shift_embedding_cone_extension a n s b) := by
  intro i j hij
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [index_shift_embedding_cone_extension, Sum.elim_inl, Sum.elim_inr] at hij
  · exact congrArg Sum.inl (Fin.ext hij)
  · have := i.2; omega
  · have := i.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · have := i.2; omega
  · have := j.2; omega
  · have := j.2; omega
  · exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

lemma jacobian_inverse_identity {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (C : tale_chart_data y n) (r c : Fin C.s) :
    aeval (Sum.elim y C.x) (∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ r) *
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c)) =
      if r = c then 1 else 0 := by
  set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
  set φ := (aeval (Sum.elim y C.x) : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ →ₐ[ℤ] K)
  have hunit : φ C.inv * (φ.mapMatrix M).det = 1 := by
    have := C.unit
    rw [map_mul, AlgHom.map_det] at this
    exact this
  have key : (φ.mapMatrix M) * (φ.mapMatrix M).adjugate = (φ.mapMatrix M).det • 1 :=
    Matrix.mul_adjugate _
  have h := congrFun (congrFun key r) c
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
  rw [map_sum]
  simp only [map_mul]
  have hadj : ∀ l, φ (M.adjugate l c) = (φ.mapMatrix M).adjugate l c := fun l => by
    have := congrFun (congrFun (RingHom.map_adjugate φ.toRingHom M) l) c
    simpa using this
  simp only [hadj]
  calc ∑ l, φ (pderiv (Sum.inr (Sum.inr l)) (C.ρ r)) * (φ C.inv * (φ.mapMatrix M).adjugate l c)
      = φ C.inv * ∑ l, (φ.mapMatrix M) r l * (φ.mapMatrix M).adjugate l c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply]
        ring
    _ = if r = c then 1 else 0 := by
        rw [h, ← mul_assoc, hunit, one_mul]

def extract_normalized_poly (hL : eval_ring_homomorphism_properties) (f : MvPolynomial ℕ ℤ) : signed_nat_list := (injective_encoding_into_fintype hL f).choose

lemma normalized_poly_eval_recovers_f (hL : eval_ring_homomorphism_properties) (f : MvPolynomial ℕ ℤ) :
    eval_at_X (extract_normalized_poly hL f) = f :=
  (injective_encoding_into_fintype hL f).choose_spec.1

def build_elimination_data (hL : eval_ring_homomorphism_properties) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K} (b : ℕ)
    (C : tale_chart_data y n) (triangular_map : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) ×
      (Fin n ⊕ Fin C.s)) : config_clause_construction :=
  (List.ofFn (fun u : Fin n => b + 2 * (u : ℕ)),
    List.ofFn (fun v : Fin C.s => b + 2 * (n + (v : ℕ))),
    List.ofFn (fun r => extract_normalized_poly hL (rename (index_shift_embedding_cone_extension a n C.s b) (C.ρ r))),
    List.ofFn (fun c => List.ofFn fun l => extract_normalized_poly hL (rename (index_shift_embedding_cone_extension a n C.s b)
      (C.inv * (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)).adjugate l c))),
    List.ofFn (fun t => (index_shift_embedding_cone_extension a n C.s b (Sum.inr (triangular_map t).1),
      index_shift_embedding_cone_extension a n C.s b (Sum.inr (triangular_map t).2.1), index_shift_embedding_cone_extension a n C.s b (Sum.inr (triangular_map t).2.2))))

lemma elimination_index_list_matches_arithmetic (hL : eval_ring_homomorphism_properties) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (C : tale_chart_data y n) (triangular_map) :
    (build_elimination_data hL b C triangular_map).eval_term =
      (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
  rw [← List.ofFn_eq_map, List.ofFn_add]
  simp [build_elimination_data, config_clause_construction.eval_term]

lemma normalized_poly_vars_bounded (hL : eval_ring_homomorphism_properties) (f : MvPolynomial ℕ ℤ) (B : ℕ) (L : List ℕ)
    (hf : ∀ i ∈ f.vars, i < B ∨ i ∈ L) : (extract_normalized_poly hL f).bounded_by_signed_list_polynomial_verification B L = true := by
  classical
  have hm := (injective_encoding_into_fintype hL f).choose_spec.2
  simp only [signed_nat_list.bounded_by_signed_list_polynomial_verification, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem]
  intro m h_m_le_n i hi
  refine hf i ((mem_vars_iff_mem_support i).2 ⟨_, hm m h_m_le_n, ?_⟩)
  simpa [Multiset.toFinsupp_support] using hi

lemma shifted_index_range_characterization (a n s b : ℕ) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    index_shift_embedding_cone_extension a n s b v < a ∨ index_shift_embedding_cone_extension a n s b v ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  rcases v with i | u | v
  · exact Or.inl i.2
  · exact Or.inr (List.mem_map.2 ⟨Fin.castAdd s u, List.mem_finRange _, by simp [index_shift_embedding_cone_extension]⟩)
  · exact Or.inr (List.mem_map.2 ⟨Fin.natAdd n v, List.mem_finRange _, by simp [index_shift_embedding_cone_extension]⟩)

lemma renamed_vars_respect_shift_range (a n s b : ℕ) (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    ∀ i ∈ (rename (index_shift_embedding_cone_extension a n s b) f).vars, i < a ∨ i ∈
      (List.finRange (n + s)).map (fun k : Fin (n + s) => b + 2 * (k : ℕ)) := by
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact shifted_index_range_characterization a n s b v

lemma elimination_data_separates_first_block (hL : eval_ring_homomorphism_properties) {K : Type} [Field K] [CharZero K] {a n : ℕ} {y : Fin a → K}
    (b : ℕ) (hb : a + n < b) (C : tale_chart_data y n) (triangular_map) :
    (build_elimination_data hL b C triangular_map).degree_threshold_bound a (a + n) = true := by
  classical
  have hG := elimination_index_list_matches_arithmetic hL b C triangular_map
  have hnd : ((List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ))).Nodup :=
    (List.nodup_finRange _).map fun k l h => Fin.ext (by simp at h; omega)
  simp only [config_clause_construction.degree_threshold_bound, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, hG,
    decide_eq_true_eq, List.contains_iff_mem]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [build_elimination_data]; omega
  · simp [build_elimination_data]
  · simp [build_elimination_data]
  · simp [build_elimination_data]
  · intro i hi
    refine ⟨?_, List.count_eq_one_of_mem hnd hi⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    omega
  · intro p hp
    obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact normalized_poly_vars_bounded hL _ a _ fun i hi => by
      rw [hG]; exact renamed_vars_respect_shift_range a n C.s b _ i hi
  · intro col hcol p hp
    obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hcol
    obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hp
    rw [← hG]
    exact normalized_poly_vars_bounded hL _ a _ fun i hi => by
      rw [hG]; exact renamed_vars_respect_shift_range a n C.s b _ i hi
  · intro t ht
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 ht
    have h : ∀ v : Fin n ⊕ Fin C.s, index_shift_embedding_cone_extension a n C.s b (Sum.inr v) ∈
        (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) := by
      intro v
      rcases shifted_index_range_characterization a n C.s b (Sum.inr v) with h | h
      · rcases v with u | v <;> simp [index_shift_embedding_cone_extension] at h <;> omega
      · exact h
    exact ⟨⟨h _, h _⟩, h _⟩

lemma shift_on_right_sum_component (a n s b : ℕ) (v : Fin n ⊕ Fin s) :
    index_shift_embedding_cone_extension a n s b (Sum.inr v) = b + 2 * (finSumFinEquiv v : ℕ) := by
  rcases v with u | v <;> simp [index_shift_embedding_cone_extension]

lemma shift_bounded_above (a n s b : ℕ) (hb : a ≤ b) (v : Fin a ⊕ Fin n ⊕ Fin s) :
    index_shift_embedding_cone_extension a n s b v < b + 2 * (n + s) := by
  rcases v with i | u | v
  · have := i.2; simp only [index_shift_embedding_cone_extension, Sum.elim_inl]; omega
  · have := u.2; simp only [index_shift_embedding_cone_extension, Sum.elim_inr, Sum.elim_inl]; omega
  · have := v.2; simp only [index_shift_embedding_cone_extension, Sum.elim_inr]; omega

lemma renamed_poly_supported_in_shifted_range (a n s b : ℕ) (hb : a ≤ b)
    (f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ) :
    rename (index_shift_embedding_cone_extension a n s b) f ∈ supported ℤ (Set.Iio (b + 2 * (n + s))) := by
  rw [mem_supported]
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ f hi)
  exact shift_bounded_above a n s b hb v

lemma elimination_polynomials_vanish_at_solution (hL : eval_ring_homomorphism_properties) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : tale_chart_data y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (index_shift_embedding_cone_extension a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (index_shift_embedding_cone_extension a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (triangular_map : Fin (a + n + 1) → (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s) × (Fin n ⊕ Fin C.s))
    (distance_triangle_ineq : ∀ t, C.x (triangular_map t).2.1 * ζ t = C.x (triangular_map t).1 - C.x (triangular_map t).2.2) :
    ∀ q ∈ (build_elimination_data hL b C triangular_map).clauses_list,
      eval_at_X q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (eval_at_X q) = 0 := by
  classical
  have hab : a ≤ b := by omega
  have hι : ζ ∘ index_shift_embedding_cone_extension a n C.s b = Sum.elim y C.x := by
    funext v
    rcases v with i | v
    · exact hy i
    · exact hgen v
  have h_aeval_eq_12 : ∀ f : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ,
      aeval ζ (rename (index_shift_embedding_cone_extension a n C.s b) f) = aeval (Sum.elim y C.x) f := fun f => by
    rw [aeval_rename, hι]
  intro q hq
  simp only [config_clause_construction.clauses_list, List.mem_append, List.mem_map, List.mem_flatMap] at hq
  rcases hq with ((⟨i, hi, rfl⟩ | hq) | ⟨⟨r, reflection_fixes_v⟩, hr, ⟨⟨c, ci⟩, hc, rfl⟩⟩) | ⟨⟨t, sc_inv_lam_pow_c⟩, ht, rfl⟩
  · rw [elimination_index_list_matches_arithmetic] at hi
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hi
    set v := finSumFinEquiv.symm k
    have hk : (k : ℕ) = (finSumFinEquiv v : ℕ) := by simp [v]
    have h1 := hgen v
    have h2 := hinv v
    rw [shift_on_right_sum_component, ← hk] at h1 h2
    have hq : eval_at_X [(false, [b + 2 * (k : ℕ), b + 2 * (k : ℕ) + 1]), (true, [])] =
        X (b + 2 * (k : ℕ)) * X (b + 2 * (k : ℕ) + 1) - 1 := by
      simp [signed_nat_list.val, sub_eq_add_neg]
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (X_mem_supported.2 ?_)
      (X_mem_supported.2 ?_)) (Subalgebra.one_mem _), ?_⟩
    · have := k.2; simp only [Set.mem_Iio]; omega
    · have := k.2; simp only [Set.mem_Iio]; omega
    · simp only [map_sub, map_mul, aeval_X, map_one, h1, h2]
      rw [mul_inv_cancel₀ (C.ne v), sub_self]
  · simp only [build_elimination_data, List.mem_ofFn] at hq
    obtain ⟨r, rfl⟩ := hq
    rw [normalized_poly_eval_recovers_f]
    exact ⟨renamed_poly_supported_in_shifted_range a n C.s b hab _, by rw [h_aeval_eq_12]; exact C.root r⟩
  · obtain ⟨-, hri, hrx⟩ := List.mem_zipIdx hr
    obtain ⟨-, hci, hcx⟩ := List.mem_zipIdx hc
    simp only [build_elimination_data, List.length_ofFn, zero_add] at hri hci
    simp only [build_elimination_data, Nat.sub_zero, List.getElem_ofFn] at hrx hcx
    set R : Fin C.s := ⟨reflection_fixes_v, hri⟩
    set integral_valuation_lift : Fin C.s := ⟨ci, hci⟩
    set ι := index_shift_embedding_cone_extension a n C.s b
    set M := Matrix.of fun i j : Fin C.s => pderiv (Sum.inr (Sum.inr j)) (C.ρ i)
    set S : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin C.s) ℤ :=
      ∑ l, pderiv (Sum.inr (Sum.inr l)) (C.ρ R) * (C.inv * M.adjugate l integral_valuation_lift)
    have hδ : eval_at_X (if reflection_fixes_v = ci then [(false, [])] else []) = if R = integral_valuation_lift then 1 else 0 := by
      by_cases h : reflection_fixes_v = ci
      · have : R = integral_valuation_lift := Fin.ext h
        simp [h, this, signed_nat_list.val]
      · have : R ≠ integral_valuation_lift := fun e => h (congrArg Fin.val e)
        simp [h, this, signed_nat_list.val]
    have hq : eval_at_X ((signed_nat_list.mul_polynomials_signed_list_polynomial_verification ((build_elimination_data hL b C triangular_map).2.1.map fun l => r.expand_by_count l) c).sub_2
        (if reflection_fixes_v = ci then [(false, [])] else [])) = rename ι S - if R = integral_valuation_lift then 1 else 0 := by
      rw [eval_at_X_subtractive hL, hδ, hrx, hcx]
      simp only [build_elimination_data, List.map_ofFn]
      rw [inner_product_of_fn hL]
      simp only [S, map_sum, map_mul]
      refine congrArg (· - _) (Finset.sum_congr rfl fun l _ => ?_)
      simp only [Function.comp_apply, eval_at_X_partial_derivative hL, normalized_poly_eval_recovers_f]
      rw [← pderiv_rename (index_shift_embedding_injective a n C.s b hab)]
      rfl
    rw [hq]
    refine ⟨Subalgebra.sub_mem _ (renamed_poly_supported_in_shifted_range a n C.s b hab S) ?_, ?_⟩
    · split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · rw [map_sub, h_aeval_eq_12, jacobian_inverse_identity C R integral_valuation_lift]
      split_ifs <;> simp
  · obtain ⟨-, hti, hx⟩ := List.mem_zipIdx ht
    simp only [build_elimination_data, List.length_ofFn, zero_add] at hti
    simp only [build_elimination_data, Nat.sub_zero, List.getElem_ofFn] at hx
    rw [hx]
    dsimp only
    set T : Fin (a + n + 1) := ⟨sc_inv_lam_pow_c, hti⟩
    set ι := index_shift_embedding_cone_extension a n C.s b
    have hq : eval_at_X [(false, [ι (Sum.inr (triangular_map T).2.1), sc_inv_lam_pow_c]), (true, [ι (Sum.inr (triangular_map T).1)]),
        (false, [ι (Sum.inr (triangular_map T).2.2)])] = X (ι (Sum.inr (triangular_map T).2.1)) * X sc_inv_lam_pow_c -
          X (ι (Sum.inr (triangular_map T).1)) + X (ι (Sum.inr (triangular_map T).2.2)) := by
      simp [signed_nat_list.val]
      ring
    rw [hq]
    have hlt : ∀ v, ι v ∈ Set.Iio (b + 2 * (n + C.s)) := fun v => shift_bounded_above a n C.s b hab v
    refine ⟨Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.mul_mem _
      (X_mem_supported.2 (hlt _)) (X_mem_supported.2 ?_)) (X_mem_supported.2 (hlt _)))
      (X_mem_supported.2 (hlt _)), ?_⟩
    · simp only [Set.mem_Iio]; omega
    · have h := distance_triangle_ineq T
      simp only [map_add, map_sub, map_mul, aeval_X, hgen, ι]
      have : ζ sc_inv_lam_pow_c = ζ (T : ℕ) := rfl
      rw [this, h]
      ring

lemma exists_vanishing_polynomial_extension (hL : eval_ring_homomorphism_properties) {K : Type} [Field K] [CharZero K] (a n b : ℕ)
    (ζ : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, ζ i = y i) (C : tale_chart_data y n) (hb : a + n < b)
    (hgen : ∀ i, ζ (index_shift_embedding_cone_extension a n C.s b (Sum.inr i)) = C.x i)
    (hinv : ∀ i, ζ (index_shift_embedding_cone_extension a n C.s b (Sum.inr i) + 1) = (C.x i)⁻¹)
    (distance_triangle_ineq : ∀ t : Fin (a + n + 1), ∃ i j k, C.x j * ζ t = C.x i - C.x k) :
    ∃ CC : config_clause_construction,
      CC.eval_term = (List.finRange (n + C.s)).map (fun k : Fin (n + C.s) => b + 2 * (k : ℕ)) ∧
      CC.degree_threshold_bound a (a + n) = true ∧ ∀ q ∈ CC.clauses_list,
        eval_at_X q ∈ supported ℤ (Set.Iio (b + 2 * (n + C.s))) ∧ aeval ζ (eval_at_X q) = 0 := by
  choose i j k h_witness_38 using distance_triangle_ineq
  refine ⟨build_elimination_data hL b C fun t => (i t, j t, k t), elimination_index_list_matches_arithmetic hL b C _,
    elimination_data_separates_first_block hL b hb C _, elimination_polynomials_vanish_at_solution hL a n b ζ y hy C hb hgen hinv _ h_witness_38⟩

end section_name_19

end bounded_height_framework.V.extended_scheme_height_properties.cone_extension
