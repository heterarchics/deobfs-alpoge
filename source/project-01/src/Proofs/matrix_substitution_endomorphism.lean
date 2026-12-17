import Proofs.ideal_saturation_main_2

noncomputable section

open MvPolynomial
open scoped Matrix

namespace ideal_saturation_main_theorems

namespace rational_or_closure_prop

variable {N : ℕ} {A : Type} [CommRing A]

def sig (M : Matrix (Fin N) (Fin N) A) : exponential_map_posdef N A →+* exponential_map_posdef N A :=
  (aeval (fun i => ∑ j, C (M i j) * X j) : exponential_map_posdef N A →ₐ[A] exponential_map_posdef N A).toRingHom

lemma sig_equals_subst (M : Matrix (Fin N) (Fin N) A) (F : exponential_map_posdef N A) : sig M F = derivation_frame_existence.subst M F := rfl

lemma sig_const_eq_const (M : Matrix (Fin N) (Fin N) A) (a : A) : sig M (C a) = C a := by
  rw [sig_equals_subst, derivation_frame_existence.subst, aeval_C]
  rfl

lemma subst_X_eq_linear_combination (M : Matrix (Fin N) (Fin N) A) (l : Fin N) :
    derivation_frame_existence.subst M (X l : exponential_map_posdef N A) = ∑ j, C (M l j) * X j := by
  simp [derivation_frame_existence.subst]

lemma move_eq_map_sig (g : GL (Fin N) A) (I : Ideal (exponential_map_posdef N A)) : move g I = I.map (sig g.val) := rfl

lemma comp (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (M M' : Matrix (Fin N) (Fin N) A) (F : exponential_map_posdef N A) :
    derivation_frame_existence.subst M' (derivation_frame_existence.subst M F) = derivation_frame_existence.subst (M * M') F := (pointwise_subset_of_family_eq N A F).2.1 M M'

lemma subst_inv_cancel_left (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g : GL (Fin N) A) (F : exponential_map_posdef N A) :
    derivation_frame_existence.subst g⁻¹.val (derivation_frame_existence.subst g.val F) = F := by
  rw [comp pointwise_subset_of_family_eq, Units.mul_inv, (pointwise_subset_of_family_eq N A F).1]

lemma subst_inv_cancel_right (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g : GL (Fin N) A) (F : exponential_map_posdef N A) :
    derivation_frame_existence.subst g.val (derivation_frame_existence.subst g⁻¹.val F) = F := by
  rw [comp pointwise_subset_of_family_eq, Units.inv_mul, (pointwise_subset_of_family_eq N A F).1]

lemma mem_move_iff_subst_inv_mem (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g : GL (Fin N) A) (I : Ideal (exponential_map_posdef N A)) (f : exponential_map_posdef N A) :
    f ∈ move g I ↔ derivation_frame_existence.subst g⁻¹.val f ∈ I := by
  rw [move_eq_map_sig]
  constructor
  · intro hf
    have hle : I.map (sig g.val) ≤ I.comap (sig g⁻¹.val) := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, Ideal.mem_comap, sig_equals_subst, sig_equals_subst, subst_inv_cancel_left pointwise_subset_of_family_eq]
      exact hp
    have h2 := hle hf
    rwa [Ideal.mem_comap, sig_equals_subst] at h2
  · intro hf
    have h2 := Ideal.mem_map_of_mem (sig g.val) hf
    rwa [sig_equals_subst, subst_inv_cancel_right pointwise_subset_of_family_eq] at h2

lemma subst_mem_move_iff (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g : GL (Fin N) A) (I : Ideal (exponential_map_posdef N A)) (f : exponential_map_posdef N A) :
    derivation_frame_existence.subst g.val f ∈ move g I ↔ f ∈ I := by
  rw [mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq, subst_inv_cancel_left pointwise_subset_of_family_eq]

lemma move_one_eq_id_alt (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (I : Ideal (exponential_map_posdef N A)) : move 1 I = I := by
  ext f
  rw [mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq, inv_one, Units.val_one, (pointwise_subset_of_family_eq N A f).1]

lemma move_mul_matrix_substitution_ideal_preservation (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g h : GL (Fin N) A) (I : Ideal (exponential_map_posdef N A)) :
    move h (move g I) = move (g * h) I := by
  ext f
  rw [mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq, mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq, mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq, comp pointwise_subset_of_family_eq, mul_inv_rev, Units.val_mul]

def mod_index {R : Type} [CommRing R] (I : Ideal R) (F : R) : Ideal R where
  carrier := {p | p * F ∈ I}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * F ∈ I
    rw [add_mul]
    exact I.add_mem ha hb
  zero_mem' := by
    show (0 : R) * F ∈ I
    rw [zero_mul]
    exact I.zero_mem
  smul_mem' := fun c p hp => by
    show c • p * F ∈ I
    rw [smul_eq_mul, mul_assoc]
    exact I.mul_mem_left c hp

lemma nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz {R ι : Type} [CommRing R] [Fintype ι] (I : Ideal R) (F : R) (y a : ι → R)
    (hy : ∀ j, ∃ e : ℕ, y j ^ e * F ∈ I) : ∃ e : ℕ, (∑ j, a j * y j) ^ e * F ∈ I := by
  have hr : (∑ j, a j * y j) ∈ (mod_index I F).radical := by
    refine sum_mem fun j _ => Ideal.mul_mem_left _ _ ?_
    obtain ⟨e, he⟩ := hy j
    exact Ideal.mem_radical_of_pow_mem (Ideal.le_radical (show y j ^ e ∈ mod_index I F from he))
  obtain ⟨e, he⟩ : ∃ e : ℕ, (∑ j, a j * y j) ^ e ∈ mod_index I F := hr
  exact ⟨e, he⟩

lemma X_eq_subst_inv_expand (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g : GL (Fin N) A) (l : Fin N) :
    (X l : exponential_map_posdef N A) = ∑ j, C (g.val l j) * derivation_frame_existence.subst g⁻¹.val (X j) := by
  calc (X l : exponential_map_posdef N A) = derivation_frame_existence.subst g⁻¹.val (derivation_frame_existence.subst g.val (X l)) := (subst_inv_cancel_left pointwise_subset_of_family_eq g _).symm
    _ = _ := by
      rw [subst_X_eq_linear_combination]
      simp only [← sig_equals_subst, map_sum, map_mul, sig_const_eq_const]

lemma move_commute_matrix_substitution_ideal_preservation (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g : GL (Fin N) A) (I : Ideal (exponential_map_posdef N A)) :
    saturation_2 (move g I) = move g (saturation_2 I) := by
  ext f
  rw [mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq g (saturation_2 I)]
  have key : ∀ (l : Fin N) (e : ℕ), X l ^ e * f ∈ move g I ↔
      derivation_frame_existence.subst g⁻¹.val (X l) ^ e * derivation_frame_existence.subst g⁻¹.val f ∈ I := by
    intro l e
    simp only [mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq, ← sig_equals_subst, map_mul, map_pow]
  show (∀ l, ∃ e : ℕ, X l ^ e * f ∈ move g I) ↔ ∀ l, ∃ e : ℕ, X l ^ e * derivation_frame_existence.subst g⁻¹.val f ∈ I
  simp only [key]
  constructor
  · intro h l
    rw [X_eq_subst_inv_expand pointwise_subset_of_family_eq g l]
    exact nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz I _ (fun j => derivation_frame_existence.subst g⁻¹.val (X j)) (fun j => C (g.val l j)) h
  · intro h l
    rw [subst_X_eq_linear_combination]
    exact nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz I _ X (fun j => C (g⁻¹.val l j)) h

lemma gen_subst_eq_move_gen_jacobian_submatrix_transfer (g : GL (Fin N) A) {J : Type} (G : J → exponential_map_posdef N A) :
    gen (fun j => derivation_frame_existence.subst g.val (G j)) = move g (gen G) := by
  unfold gen
  rw [move_eq_map_sig, Ideal.map_span, ← Set.range_comp]
  try rfl

lemma move_map_ring_hom (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g : GL (Fin N) A) (I : Ideal (exponential_map_posdef N A)) {B : Type} [CommRing B]
    (ψ : A →+* B) : (move g I).map (map ψ) = move (Matrix.GeneralLinearGroup.map ψ g) (I.map (map ψ)) := by
  rw [move_eq_map_sig, move_eq_map_sig, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun F => ((pointwise_subset_of_family_eq N A F).2.2.2.2.2.1 B ψ).1 g.val

lemma eval_subst_eq_height_degree_bounds_2 {k : Type} [CommRing k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A) (x : Fin N → k)
    (F : exponential_map_posdef N A) : eval₂ φ x (derivation_frame_existence.subst M F) = eval₂ φ ((M.map φ) *ᵥ x) F := by
  have h : (eval₂Hom φ x).comp (sig M) = eval₂Hom φ ((M.map φ) *ᵥ x) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [sig_const_eq_const]
    · simp [sig_equals_subst, subst_X_eq_linear_combination, Matrix.mulVec, dotProduct]
  exact congrArg (fun r : exponential_map_posdef N A →+* k => r F) h

lemma gl_matrix_mul_vec_ne_zero_iff {k : Type} [CommRing k] (u : GL (Fin N) k) (x : Fin N → k) :
    u.val *ᵥ x ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    exact h (by rw [hx, Matrix.mulVec_zero])
  · intro h hx
    apply h
    have : u⁻¹.val *ᵥ (u.val *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [← this, hx, Matrix.mulVec_zero]

lemma mem_gen_subst_iff (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g : GL (Fin N) A) (I : Ideal (exponential_map_posdef N A)) {k : Type} [Field k]
    (φ : A →+* k) (x : Fin N → k) : is_pull_family (move g I) φ x ↔ is_pull_family I φ ((g.val.map φ) *ᵥ x) := by
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  unfold is_pull_family
  rw [← hu, gl_matrix_mul_vec_ne_zero_iff]
  refine and_congr Iff.rfl ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · have := h _ ((subst_mem_move_iff pointwise_subset_of_family_eq g I f).2 hf)
    rwa [eval_subst_eq_height_degree_bounds_2, ← hu] at this
  · rw [← subst_inv_cancel_right pointwise_subset_of_family_eq g f, eval_subst_eq_height_degree_bounds_2, ← hu]
    exact h _ ((mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq g I f).1 hf)

lemma parametrized_family_existence (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) {k : Type} [Field k] (φ : A →+* k) (M : Matrix (Fin N) (Fin N) A)
    (x w : Fin N → k) (F : exponential_map_posdef N A) : ∑ i, eval₂ φ x (pderiv i (derivation_frame_existence.subst M F)) * w i =
      ∑ i, eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) * ((M.map φ) *ᵥ w) i := by
  have h1 : ∀ j, eval₂ φ x (pderiv j (derivation_frame_existence.subst M F)) =
      ∑ i, M.map φ i j * eval₂ φ ((M.map φ) *ᵥ x) (pderiv i F) := by
    intro j
    have := (pointwise_subset_of_family_eq N k (map φ F)).2.2.2.2.2.2.2.1 (M.map φ) x j
    rw [← ((pointwise_subset_of_family_eq N A F).2.2.2.2.2.1 k φ).1 M] at this
    simpa only [pderiv_map, eval_map] using this
  simp only [h1, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma move_gl_preserves_tangent_space (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g : GL (Fin N) A) (I : Ideal (exponential_map_posdef N A)) {k : Type} [Field k]
    (φ : A →+* k) (x w : Fin N → k) : w ∈ base_to_add_hom (move g I) φ x ↔
      (g.val.map φ) *ᵥ w ∈ base_to_add_hom I φ ((g.val.map φ) *ᵥ x) := by
  simp only [base_to_add_hom, Set.mem_ofPred_eq]
  constructor
  · intro h f hf
    have := h _ ((subst_mem_move_iff pointwise_subset_of_family_eq g I f).2 hf)
    rwa [parametrized_family_existence pointwise_subset_of_family_eq] at this
  · intro h f hf
    rw [← subst_inv_cancel_right pointwise_subset_of_family_eq g f, parametrized_family_existence pointwise_subset_of_family_eq]
    exact h _ ((mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq g I f).1 hf)

lemma move_gl_preserves_radical (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g : GL (Fin N) A) (I : Ideal (exponential_map_posdef N A)) (hI : has_rational_expansion I) :
    has_rational_expansion (move g I) := by
  intro k _ _ φ l hl
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin N) k, u.val = g.val.map φ :=
    ⟨Matrix.GeneralLinearGroup.map φ g, rfl⟩
  have h2 : l ᵥ* u⁻¹.val = 0 := by
    refine hI k φ _ fun y hy => ?_
    have hx : is_pull_family (move g I) φ (u⁻¹.val *ᵥ y) := by
      rw [mem_gen_subst_iff pointwise_subset_of_family_eq, ← hu, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      exact hy
    have h3 := hl _ hx
    change l ⬝ᵥ (u⁻¹.val *ᵥ y) = 0 at h3
    change (l ᵥ* u⁻¹.val) ⬝ᵥ y = 0
    rwa [Matrix.dotProduct_mulVec] at h3
  calc l = (l ᵥ* u⁻¹.val) ᵥ* u.val := by
        rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
    _ = 0 := by rw [h2, Matrix.zero_vecMul]

lemma homogeneous_component_rename_mul_pow (c q : exponential_map_posdef N A) (e D : ℕ) (hq : q.IsHomogeneous e) :
    homogeneousComponent (D + e) (c * q) = homogeneousComponent D c * q := by
  have step : ∀ i, homogeneousComponent (D + e) (homogeneousComponent i c * q) =
      if D = i then homogeneousComponent i c * q else 0 := by
    intro i
    rw [homogeneousComponent_of_mem (m := D + e) (n := i + e) (p := homogeneousComponent i c * q)
      ((homogeneousComponent_isHomogeneous i c).mul hq)]
    by_cases h : D = i
    · simp [h]
    · simp [h]
  conv_lhs => rw [← sum_homogeneousComponent (φ := c), Finset.sum_mul, map_sum]
  simp only [step, Finset.sum_ite_eq, Finset.mem_range]
  by_cases h : D < c.totalDegree + 1
  · rw [if_pos h]
  · rw [if_neg h, homogeneousComponent_eq_zero (n := D) (φ := c) (by omega), zero_mul]

lemma move_gl_preserves_prime (pointwise_subset_of_family_eq : derivation_frame_existence.subst_operational_identities) (g : GL (Fin N) A) (I : Ideal (exponential_map_posdef N A)) (hs : saturation_2 I = I)
    (hI : linear_generation_condition I) : linear_generation_condition (move g I) := by
  intro e gg hgg hcomp
  obtain ⟨y, hy⟩ : ∃ y : Fin N → exponential_map_posdef N A, ∀ l, y l = derivation_frame_existence.subst g⁻¹.val (X l) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin N → exponential_map_posdef N A, ∀ l, h l = derivation_frame_existence.subst g⁻¹.val (gg l) := ⟨_, fun _ => rfl⟩
  have hyh : ∀ l, (y l ^ e).IsHomogeneous e := fun l => by
    have := ((pointwise_subset_of_family_eq N A (X l)).2.2.1 g⁻¹.val 1 (isHomogeneous_X (R := A) l)).pow e
    rw [hy l]
    simpa only [one_mul] using this
  have h_shifted_eval : ∀ l, (h l).IsHomogeneous (e + 1) := fun l => by
    rw [hh l]
    exact (pointwise_subset_of_family_eq N A (gg l)).2.2.1 g⁻¹.val (e + 1) (hgg l)
  have h_x_eq_four_y_sq : ∀ m, (X m : exponential_map_posdef N A) = ∑ l, C (g.val m l) * y l := fun m => by
    simp only [hy]
    exact X_eq_subst_inv_expand pointwise_subset_of_family_eq g m
  have norm_inv_two_complex_le_one : ∀ l l', y l' ^ e * h l - y l ^ e * h l' ∈ I := fun l l' => by
    have := (mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq g I _).1 (hcomp l l')
    simp only [hy, hh]
    simpa only [← sig_equals_subst, map_sub, map_mul, map_pow] using this
  have hK : ∀ m, ∃ mu_prime_at_base : ℕ, (X m : exponential_map_posdef N A) ^ mu_prime_at_base ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    obtain ⟨mu_prime_at_base, h0⟩ := nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz (Ideal.span (Set.range fun l => y l ^ e)) 1 y (fun l => C (g.val m l))
      (fun j => ⟨e, by rw [mul_one]; exact Ideal.subset_span ⟨j, rfl⟩⟩)
    exact ⟨mu_prime_at_base, by rw [h_x_eq_four_y_sq m]; simpa only [mul_one] using h0⟩
  choose mu_prime_at_base h_e_eq_zero using hK
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = e + ∑ m, mu_prime_at_base m := ⟨_, rfl⟩
  have heE : e ≤ E := by omega
  have energy_eq : ∀ m, (X m : exponential_map_posdef N A) ^ E ∈ Ideal.span (Set.range fun l => y l ^ e) := fun m => by
    have h1 : mu_prime_at_base m ≤ E := by
      rw [hE]
      exact Nat.le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le (mu_prime_at_base i)) (Finset.mem_univ m))
        (Nat.le_add_left _ _)
    rw [← Nat.sub_add_cancel h1, pow_add]
    exact Ideal.mul_mem_left _ _ (h_e_eq_zero m)
  choose c hc using fun m => (Submodule.mem_span_range_iff_exists_fun (R := exponential_map_posdef N A)).1 (energy_eq m)
  obtain ⟨c', h_posdef⟩ : ∃ c' : Fin N → Fin N → exponential_map_posdef N A,
      ∀ m l, c' m l = homogeneousComponent (E - e) (c m l) := ⟨_, fun _ _ => rfl⟩
  have hc' : ∀ m, (X m : exponential_map_posdef N A) ^ E = ∑ l, c' m l * y l ^ e := fun m => by
    have h1 := congrArg (fun p => homogeneousComponent E p) (hc m)
    try dsimp only at h1
    rw [homogeneousComponent_eq_self (isHomogeneous_X_pow (R := A) m E), map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    have key := homogeneous_component_rename_mul_pow (c m l) (y l ^ e) e (E - e) (hyh l)
    rw [Nat.sub_add_cancel heE] at key
    rw [smul_eq_mul, key, h_posdef]
  obtain ⟨G', hG'⟩ : ∃ G' : Fin N → exponential_map_posdef N A, ∀ m, G' m = ∑ l, c' m l * h l := ⟨_, fun _ => rfl⟩
  have hG : ∀ m, (G' m).IsHomogeneous (E + 1) := fun m => by
    have := IsHomogeneous.sum Finset.univ (fun l => c' m l * h l) (E - e + (e + 1))
      (fun l _ => by rw [h_posdef]; exact (homogeneousComponent_isHomogeneous _ _).mul (h_shifted_eval l))
    rw [hG' m]
    rwa [show E - e + (e + 1) = E + 1 by omega] at this
  have hU : ∀ m l, ∑ l', c' m l' * (y l' ^ e * h l - y l ^ e * h l') =
      X m ^ E * h l - y l ^ e * G' m := by
    intro m l
    rw [hc' m, hG' m, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hUI : ∀ m l, X m ^ E * h l - y l ^ e * G' m ∈ I := fun m l => by
    rw [← hU m l]
    exact sum_mem fun l' _ => I.mul_mem_left _ (norm_inv_two_complex_le_one l l')
  have compat : ∀ m m', X m' ^ E * G' m - X m ^ E * G' m' ∈ I := fun m m' => by
    have eq : X m' ^ E * G' m - X m ^ E * G' m' =
        ∑ l, c' m l * (X m' ^ E * h l - y l ^ e * G' m') := by
      rw [hc' m, hG' m, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq]
    exact sum_mem fun l _ => I.mul_mem_left _ (hUI m' l)
  obtain ⟨pair_zero_eq_eq, rational_in_zmultiples_implies_zero, h_zmultiples_implies_zero⟩ := hI E G' hG compat
  have hl : ∀ l, h l - y l ^ e * pair_zero_eq_eq ∈ I := fun l => by
    rw [← hs]
    show ∀ m, ∃ u : ℕ, X m ^ u * (h l - y l ^ e * pair_zero_eq_eq) ∈ I
    intro m
    refine ⟨E, ?_⟩
    have eq : X m ^ E * (h l - y l ^ e * pair_zero_eq_eq) =
        (X m ^ E * h l - y l ^ e * G' m) + y l ^ e * (G' m - X m ^ E * pair_zero_eq_eq) := by ring
    rw [eq]
    exact I.add_mem (hUI m l) (I.mul_mem_left _ (h_zmultiples_implies_zero m))
  refine ⟨derivation_frame_existence.subst g.val pair_zero_eq_eq, (pointwise_subset_of_family_eq N A pair_zero_eq_eq).2.2.1 g.val 1 rational_in_zmultiples_implies_zero, fun l => ?_⟩
  have e1 : derivation_frame_existence.subst g⁻¹.val (gg l - X l ^ e * derivation_frame_existence.subst g.val pair_zero_eq_eq) = h l - y l ^ e * pair_zero_eq_eq := by
    rw [hh l, hy l]
    conv_rhs => rw [← subst_inv_cancel_left pointwise_subset_of_family_eq g pair_zero_eq_eq]
    simp only [← sig_equals_subst, map_sub, map_mul, map_pow]
  rw [mem_move_iff_subst_inv_mem pointwise_subset_of_family_eq, e1]
  exact hl l

end rational_or_closure_prop

theorem gl_action_main_implication : derivation_frame_existence.subst_operational_identities → gl_action_axioms := by
  intro pointwise_subset_of_family_eq
  unfold gl_action_axioms
  intro N A _ I g
  exact ⟨rational_or_closure_prop.move_one_eq_id_alt pointwise_subset_of_family_eq I, fun f => rational_or_closure_prop.subst_mem_move_iff pointwise_subset_of_family_eq g I f, fun h => rational_or_closure_prop.move_mul_matrix_substitution_ideal_preservation pointwise_subset_of_family_eq g h I,
    rational_or_closure_prop.move_commute_matrix_substitution_ideal_preservation pointwise_subset_of_family_eq g I, fun J G => rational_or_closure_prop.gen_subst_eq_move_gen_jacobian_submatrix_transfer g G, fun B _ ψ => rational_or_closure_prop.move_map_ring_hom pointwise_subset_of_family_eq g I ψ,
    fun k _ φ x => ⟨rational_or_closure_prop.mem_gen_subst_iff pointwise_subset_of_family_eq g I φ x, fun w => rational_or_closure_prop.move_gl_preserves_tangent_space pointwise_subset_of_family_eq g I φ x w⟩,
    rational_or_closure_prop.move_gl_preserves_radical pointwise_subset_of_family_eq g I, fun hs hI => rational_or_closure_prop.move_gl_preserves_prime pointwise_subset_of_family_eq g I hs hI⟩

end ideal_saturation_main_theorems
