module
public import Proofs.matrix_reduction_bundle

@[expose] public section

noncomputable section
namespace bounded_height_framework.One
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)

namespace tower_exponential_bounds

section Algebra
variable {γ ι S : Type} [CommRing S]

lemma eval_subst_commute_tower_exponential_bounds (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_at_derivation c x P = eval x (subst c P) := by
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [eval_at_derivation]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, hp, map_mul, map_mul]
    cases n <;> simp [eval_at_derivation]

lemma eval_subst_pderiv_commute_tower_exponential_bounds (c : γ → S) (x : ι → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_at_derivation c x (pderiv (Sum.inr l) P) = eval x (pderiv l (subst c P)) := by
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [eval_at_derivation]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    have e1 := eval_subst_commute_tower_exponential_bounds c x p
    simp only [subst] at e1
    rw [pderiv_mul, map_mul, pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, hp, e1]
    cases n with
    | inl k => simp [eval_at_derivation]
    | inr j =>
      by_cases h : j = l
      · subst h; simp [eval_at_derivation]
      · simp [eval_at_derivation, h]

lemma gheight_support_bound {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ) (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases boolean_component_weight : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) boolean_component_weight
      · simp [Finsupp.notMem_support_iff.mp boolean_component_weight]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

lemma sum_monomial_coeff_natAbs_le_card {α τ : Type} (t : Finset α) (e : α → τ →₀ ℕ) :
    ∑ a ∈ (∑ j ∈ t, monomial (e j) (1 : ℤ)).support, ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs
      ≤ t.card := by
  classical
  have hc : ∀ a, (∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a = ((t.filter (e · = a)).card : ℤ) := by
    intro a
    simp [coeff_monomial, Finset.sum_boole]
  have hsub : (∑ j ∈ t, monomial (e j) (1 : ℤ)).support ⊆ t.image e := by
    intro a ha
    rw [mem_support_iff, hc] at ha
    have kernel_nonzero : (t.filter (e · = a)).Nonempty := Finset.card_ne_zero.mp (by exact_mod_cast ha)
    obtain ⟨j, hj⟩ := kernel_nonzero
    rw [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr ⟨j, hj.1, hj.2⟩
  calc _ ≤ ∑ a ∈ t.image e, ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ a ∈ t.image e, (t.filter (e · = a)).card := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hc]; simp
    _ = t.card := (Finset.card_eq_sum_card_image e t).symm

end Algebra

section Locus
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

abbrev sigma_support_index := Σ i : Fin r, (ρ i).support

def lifted_polynomial (i : Fin r) : MvPolynomial (sigma_support_index ρ ⊕ Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ (ρ i).support.attach, X (Sum.inl ⟨i, m⟩) * rename Sum.inr (monomial (m : Fin s ⊕ Fin r →₀ ℕ) 1)

def fst_divisor_height (k : sigma_support_index ρ) : ℚ := (ρ k.1).coeff k.2

def new_structure_instance : system_data (Fin s) r where
  γ := sigma_support_index ρ
  c := fst_divisor_height ρ
  s := s
  e := Function.Embedding.refl _
  R _ := 0
  ρ := lifted_polynomial ρ

lemma subst_lifted_eq_map (i : Fin r) :
    subst (fst_divisor_height ρ) (lifted_polynomial ρ i) = map (Int.castRingHom ℚ) (ρ i) := by
  conv_rhs => rw [as_sum (ρ i), map_sum, ← Finset.sum_attach (ρ i).support]
  rw [lifted_polynomial, subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : Fin s ⊕ Fin r →₀ ℕ))]
  simp [fst_divisor_height, Finsupp.prod]

lemma eval_lifted_eq_aeval (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) :
    eval_at_derivation (new_structure_instance ρ).c x ((new_structure_instance ρ).ρ i) = aeval x (ρ i) := by
  show eval_at_derivation (fst_divisor_height ρ) x (lifted_polynomial ρ i) = _
  rw [eval_subst_commute_tower_exponential_bounds, subst_lifted_eq_map, eval_map, aeval_def, algebraMap_int_eq]

lemma eval_pderiv_lifted_eq_aeval_pderiv (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) (l : Fin s ⊕ Fin r) :
    eval_at_derivation (new_structure_instance ρ).c x (pderiv (Sum.inr l) ((new_structure_instance ρ).ρ i)) = aeval x (pderiv l (ρ i)) := by
  show eval_at_derivation (fst_divisor_height ρ) x (pderiv (Sum.inr l) (lifted_polynomial ρ i)) = _
  rw [eval_subst_pderiv_commute_tower_exponential_bounds, subst_lifted_eq_map, pderiv_map, eval_map, aeval_def, algebraMap_int_eq]

lemma aeval_subst_lifted_eq_aeval (x : Fin s ⊕ Fin r → ℚ) :
    aeval x (det_ratio_def fun i => subst (new_structure_instance ρ).c ((new_structure_instance ρ).ρ i)) = aeval x (det_ratio_def ρ) := by
  show aeval x (det_ratio_def fun i => subst (fst_divisor_height ρ) (lifted_polynomial ρ i)) = _
  simp_rw [subst_lifted_eq_map]
  have h : det_ratio_def (fun i => map (Int.castRingHom ℚ) (ρ i)) = map (Int.castRingHom ℚ) (det_ratio_def ρ) := by
    unfold det_ratio_def
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [pderiv_map]
  rw [h, ← algebraMap_int_eq, aeval_map_algebraMap]

lemma symmetric_term_decomposition (k : sigma_support_index ρ) (m : Fin s ⊕ Fin r →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (sigma_support_index ρ ⊕ Fin s ⊕ Fin r) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

lemma homogeneous_bound_exists (i : Fin r) {D : ℕ} (hD : (ρ i).totalDegree ≤ D) :
    (lifted_polynomial ρ i).totalDegree ≤ D + 1 ∧
      ∑ a ∈ (lifted_polynomial ρ i).support, ((lifted_polynomial ρ i).coeff a).natAbs ≤ (ρ i).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : lifted_polynomial ρ i = ∑ m ∈ (ρ i).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨i, m⟩) 1 + (m : Fin s ⊕ Fin r →₀ ℕ).mapDomain Sum.inr) (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => symmetric_term_decomposition ρ _ _
    rw [h]
    exact (sum_monomial_coeff_natAbs_le_card _ _).trans (Finset.card_attach).le

end Locus

section Growth

lemma n_le_opaque_fn (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

lemma tower_f2_monotone {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

lemma tower_succ_step_unimodular_matrix_tower_bounds (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

lemma sum_le_tower_two_succ {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [tower_succ_step_unimodular_matrix_tower_bounds]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

lemma kappa_multiplicative {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [tower_succ_step_unimodular_matrix_tower_bounds]
  exact Nat.mul_le_mul hx hy

lemma pow_le_double_pow_double_pow {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

lemma sup_exp_bound_upper_bound (L K l : ℕ) :
    2 ^ (l + 1) + (K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1)) + 2 ≤ 2 ^ 2 ^ (L + K + l + 5) := by
  have one : ∀ p, 1 ≤ 2 ^ 2 ^ p := fun p => Nat.one_le_two_pow
  have hD : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1) := sum_le_tower_two_succ le_rfl (one L)
  have prod_ne_zero_2 : (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K) := pow_le_double_pow_double_pow hD (Nat.lt_two_pow_self).le
  have hK : K ≤ 2 ^ 2 ^ (L + 1 + K) := (n_le_opaque_fn K).trans (tower_f2_monotone (by omega))
  have h1 : K * (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K + 1) := kappa_multiplicative hK prod_ne_zero_2
  have h2 : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1 + K + 1) := hD.trans (tower_f2_monotone (by omega))
  have hg := (sum_le_tower_two_succ h1 h2).trans (tower_f2_monotone (p := L + 1 + K + 1 + 1) (q := L + K + l + 3) (by omega))
  have ha : 2 ^ (l + 1) ≤ 2 ^ 2 ^ (L + K + l + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (tower_f2_monotone (by omega))
  have h_sum_le_tower := sum_le_tower_two_succ ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + K + l + 3 + 1) := (n_le_opaque_fn 2).trans (tower_f2_monotone (by omega))
  exact sum_le_tower_two_succ h_sum_le_tower htwo

lemma iterate_bound_six_steps (h_growth_axioms : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (l g Z : ℕ) (one_point_weighted_sum_probabilistic_independence_bounds : 2 ^ (l + 1) + g + 2 ≤ 2 ^ 2 ^ Z) :
    (tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (l + 1)))^[9 ^ 8] g ≤ 2 ^ 2 ^ (Z + (l + 5) * (2 * 9 ^ 8)) := by
  refine ((h_growth_axioms _).2.1 _ g).trans (pow_le_double_pow_double_pow one_point_weighted_sum_probabilistic_independence_bounds ?_)
  rw [pow_mul (2 : ℕ) (l + 5)]
  refine Nat.pow_le_pow_left ?_ _
  have : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
  have h : 2 ^ (l + 5) = 16 * 2 ^ (l + 1) := by rw [show l + 5 = (l + 1) + 4 by omega, pow_add]; ring
  omega

lemma linear_bound_on_c (K k L : ℕ) (hk : 0 < k) :
    let l := 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)
    L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) + 2 ≤ threshold_parameter K k L := by
  intro l
  set P := k * (K + 1) ^ 3 * (L + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLP : L ≤ P := by
    have : 1 ≤ k * (K + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hKP : K ≤ P := by
    have h1 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (K + 1) ^ 3 ≤ P := by
      rw [hP]
      exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos L))
    omega
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * ((K + 1) * (L + 1)) := by nlinarith
  have hl : l ≤ 4100 * P := by
    calc l ≤ 100 * k * (K + 1) ^ 2 * (41 * ((K + 1) * (L + 1))) := Nat.mul_le_mul_left _ hy
      _ = 4100 * P := by rw [hP]; ring
  have hN : threshold_parameter K k L = 10 ^ 12 * P := by rw [threshold_parameter, hP]; ring
  rw [hN]
  norm_num
  omega

lemma poly_exp_bound_tower_exponential_bounds (m E s K g D B : ℕ) (hE : 1 ≤ E) (h_witt_in_filter : g ≤ E) (hD : D ≤ g) (hs : s ≤ K)
    (hB : (K + 3) * E ^ 2 ≤ B) : (m * (E + 1) ^ s + 2) ^ E * (2 + g * D) ≤ (m + 2) ^ B := by
  have hu : 2 ≤ m + 2 := by omega
  have h1 : 1 ≤ (E + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  have implies_euclidean_plane : E + 1 ≤ (m + 2) ^ E :=
    Nat.succ_le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hu E))
  have hbase : m * (E + 1) ^ s + 2 ≤ (m + 2) ^ (1 + E * s) := by
    calc m * (E + 1) ^ s + 2 ≤ (m + 2) * (E + 1) ^ s := by nlinarith
      _ ≤ (m + 2) * ((m + 2) ^ E) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left implies_euclidean_plane s)
      _ = (m + 2) ^ (1 + E * s) := by rw [← pow_mul, pow_add, pow_one]
  have h_g_d_bound : 2 + g * D ≤ (m + 2) ^ (E * E + 1) := by
    have : g * D ≤ E * E := Nat.mul_le_mul h_witt_in_filter (hD.trans h_witt_in_filter)
    have h2 : E * E + 1 < 2 ^ (E * E + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (E * E + 1) ≤ (m + 2) ^ (E * E + 1) := Nat.pow_le_pow_left hu _
    omega
  have exp_nilpotent_intertiner : (1 + E * s) * E + (E * E + 1) ≤ B := by
    have : E ≤ E * E := Nat.le_mul_self E
    have : E * s * E ≤ K * (E * E) := by nlinarith
    nlinarith
  calc (m * (E + 1) ^ s + 2) ^ E * (2 + g * D)
      ≤ ((m + 2) ^ (1 + E * s)) ^ E * (m + 2) ^ (E * E + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase E) h_g_d_bound
    _ = (m + 2) ^ ((1 + E * s) * E + (E * E + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ (m + 2) ^ B := Nat.pow_le_pow_right (by omega) exp_nilpotent_intertiner

lemma poly_bound_succ_power (K k L : ℕ) (algebra_map_mem_2 : k ≤ 2 ^ L) :
    (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + 2 ^ L + 10 * K + 20) ≤
      2 ^ (2 * L + 4 * K + 40) := by
  have h2 : 2 ^ (2 * L + 4 * K + 40) = 2 ^ 40 * (2 ^ L * 2 ^ L * (2 ^ K * 2 ^ K * (2 ^ K * 2 ^ K))) := by ring
  set A := 2 ^ L with hA
  set B := 2 ^ K with hB
  have hA1 : L + 1 ≤ A := Nat.lt_two_pow_self
  have hB1 : K + 1 ≤ B := Nat.lt_two_pow_self
  rw [h2]
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * (A * B) := by nlinarith
  have transfer_prop_a : (K + 1) ^ 2 ≤ B * B := by nlinarith
  have step : 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) ≤ 100 * A * (B * B) * (41 * (A * B)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ algebra_map_mem_2) transfer_prop_a) hy
  have h_j_bound_2 : A + 10 * K + 20 ≤ 31 * (A * B) := by nlinarith
  calc (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + A + 10 * K + 20)
      ≤ B * (2 * (100 * A * (B * B) * (41 * (A * B))) + 31 * (A * B)) := by
        apply Nat.mul_le_mul hB1; omega
    _ ≤ 2 ^ 40 * (A * A * (B * B * (B * B))) := by
        have : 1 ≤ A := by omega
        have : 1 ≤ B := by omega
        have : A * B ≤ A * A * (B * B * B) := by
          have : 1 ≤ A * (B * B) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          nlinarith
        nlinarith

end Growth

section gl_final_implication
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

lemma map_totalDegree_le_tower_exponential_bounds {σ : Type} (f : ℤ →+* ℚ) (P : MvPolynomial σ ℤ) :
    (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

lemma height_le_log_natAbs (n : ℤ) {B : ℕ} (hB : 1 ≤ B) (hn : n.natAbs ≤ B) : diophantine_approximation_height_bounds.ht (n : ℚ) ≤ Real.log B := by
  rw [diophantine_approximation_height_bounds.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Rat.num_intCast,
    Rat.den_intCast]
  have h0 : (0 : ℝ) < (max n.natAbs 1 : ℕ) := by exact_mod_cast lt_max_of_lt_right one_pos
  exact Real.log_le_log h0 (by exact_mod_cast max_le hn hB)

lemma card_bounded_by_K_D_plus_one_pow_K {D K : ℕ} (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    Fintype.card (sigma_support_index ρ) ≤ K * (D + 1) ^ K := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  calc ∑ i, (ρ i).support.card ≤ ∑ _i : Fin r, (D + 1) ^ K := Finset.sum_le_sum fun i _ =>
        (gheight_support_bound _ (hD i)).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    _ = r * (D + 1) ^ K := by simp
    _ ≤ K * (D + 1) ^ K := Nat.mul_le_mul_right _ (by omega)

lemma log_bound_by_G_seventh {X D : ℕ} (hX : 2 ≤ X) (hρ : ∀ i, height_bound_implications.algebraic_height_bounds_3.choice_admissibility X D (ρ i)) :
    (new_structure_instance ρ).conductor_sum ≤ 1 + Fintype.card (sigma_support_index ρ) * (D * Real.log X) := by
  show 1 + ∑ k : sigma_support_index ρ, diophantine_approximation_height_bounds.ht (fst_divisor_height ρ k) ≤ _
  have h : ∀ k : sigma_support_index ρ, diophantine_approximation_height_bounds.ht (fst_divisor_height ρ k) ≤ D * Real.log X := by
    intro k
    have hn : ((ρ k.1).coeff k.2).natAbs ≤ X ^ D :=
      (Finset.single_le_sum (f := fun a => ((ρ k.1).coeff a).natAbs) (fun _ _ => Nat.zero_le _) k.2.2).trans
        (hρ k.1).2
    have h1 := height_le_log_natAbs ((ρ k.1).coeff k.2) (Nat.one_le_pow _ _ (by omega)) hn
    rwa [Nat.cast_pow, Real.log_pow] at h1
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

lemma height_nonvanishing_condition {D K : ℕ} (hr : 0 < r) (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    (new_structure_instance ρ).size_bound_class (K * (D + 1) ^ K + (D + 1)) := by
  refine ⟨(card_bounded_by_K_D_plus_one_pow_K ρ hD hK).trans (Nat.le_add_right _ _), fun _ => ?_, fun i => ?_⟩
  · show main_estimates_and_descent _ (0 : MvPolynomial (sigma_support_index ρ ⊕ Fin s) ℤ)
    exact ⟨by simp, by simp⟩
  · show main_estimates_and_descent _ (lifted_polynomial ρ i)
    obtain ⟨h1, h2⟩ := homogeneous_bound_exists ρ i (hD i)
    refine ⟨h1.trans (Nat.le_add_left _ _), h2.trans ?_⟩
    have hc : (ρ i).support.card ≤ (D + 1) ^ K := (gheight_support_bound _ (hD i)).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    have hK1 : (D + 1) ^ K ≤ K * (D + 1) ^ K := Nat.le_mul_of_pos_left _ (by omega)
    exact hc.trans (hK1.trans ((Nat.le_add_right _ _).trans (Nat.lt_two_pow_self).le))

lemma tangent_condition_nonzero (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (hx : ∀ l, x l ≠ 0)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, aeval x (ρ i) = 0) (det_ratio_eq : aeval x (det_ratio_def ρ) ≠ 0) (htan : asymptotic_isometry_structure ρ x V) :
    (new_structure_instance ρ).shift_le_x x V V where
  ne_zero := hx
  zero i := by rw [eval_lifted_eq_aeval]; exact house_zero_eq_zero_house_function_and_theta_polynomials i
  h_det_ne_zero_7 := by rw [aeval_subst_lifted_eq_aeval]; exact det_ratio_eq
  etale := ⟨fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun v boolean_component_weight _ => funext fun l => boolean_component_weight l (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)⟩
  dual := htan.1
  tangent a := by
    unfold system_data.tangent_direction_condition
    intro i
    simp only [eval_pderiv_lifted_eq_aeval_pderiv]
    exact htan.2 a i
  rational_independence_exponentiation a j := htan.1 a j
  shift_le_2 a := by
    refine ⟨?_, fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim⟩
    unfold system_data.tangent_direction_condition
    intro i
    simp only [eval_pderiv_lifted_eq_aeval_pderiv]
    exact htan.2 a i

lemma tangent_condition_zeroth_order (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (htan : asymptotic_isometry_structure ρ x V)
    (g : ℕ) : (new_structure_instance ρ).existence_of_auxiliary_data_solution_point_auxiliary_data x V g 0 := by
  refine ⟨Empty, inferInstance, Empty.elim, 0, 0, by simp, fun k => k.elim, Nat.zero_le _, fun b => b.elim0, ?_⟩
  refine ⟨fun b => b.elim0, fun z => ⟨z, 0, fun i => ?_⟩, 1, 1, one_pos, one_pos, by simp, fun _ => ⟨Sum.inl, ?_,
    fun b => b.elim0⟩⟩
  · have hd := htan.1
    simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.zero_vecMul, Pi.zero_apply, add_zero]
    show z i = ∑ a : Fin s, z a * V a (Sum.inl i)
    simp [hd]
  · have h : V.submatrix id Sum.inl = 1 := by
      ext a b
      simp [htan.1, Matrix.one_apply]
    show (V.submatrix id Sum.inl).det ≠ 0
    rw [h, Matrix.det_one]
    exact one_ne_zero

end gl_final_implication

end tower_exponential_bounds

open tower_exponential_bounds in
theorem theorem_chain_four_conclusion : tower_exponential_bounds := by
  intro h_growth_axioms hint hgate K k L m hk algebra_map_mem_2 s r X ρ x V J hs hr hK hX hρ det_ratio_eq hx htan left_kernel_of_one_minus_eps hsum cl_plus_aj_bound
  have hD : ∀ i, (ρ i).totalDegree ≤ 2 ^ 2 ^ L := fun i => (hρ i).1.1
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, G = (tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (l + 1)))^[9 ^ 8] := ⟨_, rfl⟩
  have hgate' : main_statement_part_three (2 ^ (l + 1)) G := hG ▸ hgate _
  obtain ⟨W, hW⟩ : ∃ W, W = L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) := ⟨_, rfl⟩
  have h_witt_in_filter : g ≤ G g := by
    have fiber_product_construction : id ≤ tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (l + 1)) := fun b => by
      show b ≤ tower_growth_function_number_field_approximation_and_witt_vectors _ b
      unfold tower_growth_function_number_field_approximation_and_witt_vectors
      exact le_trans ((Nat.le_add_left b (2 ^ (l + 1))).trans (Nat.le_add_right _ 2)) (Nat.le_self_pow (by positivity) _)
    rw [hG]
    exact Function.id_le_iterate_of_id_le fiber_product_construction _ g
  have h_e_bounded : G g ≤ 2 ^ 2 ^ W := by
    rw [hG, hW]
    exact iterate_bound_six_steps h_growth_axioms l g _ (hg ▸ sup_exp_bound_upper_bound L K l)
  have h_size_component_2 : W + 2 ≤ threshold_parameter K k L := by
    subst hl hW
    exact linear_bound_on_c K k L hk
  have hKW : K + 3 ≤ W + 1 := by rw [hW]; omega
  clear hG hgate hW
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at h_witt_in_filter h_e_bounded
  have h_valuation_bound_5 : 2 ^ 2 ^ L ≤ g := by rw [hg]; exact (Nat.le_succ _).trans (Nat.le_add_left _ _)
  have fourier_parity : 1 ≤ E := Nat.one_le_two_pow.trans (h_valuation_bound_5.trans h_witt_in_filter)
  have hB : (K + 3) * E ^ 2 ≤ 2 ^ 2 ^ threshold_parameter K k L := by
    have implies_euclidean_plane : E ^ 2 ≤ 2 ^ 2 ^ (W + 1) := by
      rw [sq]
      exact kappa_multiplicative h_e_bounded h_e_bounded
    have h_one_le_pow : K + 3 ≤ 2 ^ 2 ^ (W + 1) := (n_le_opaque_fn _).trans (tower_f2_monotone hKW)
    exact (kappa_multiplicative h_one_le_pow implies_euclidean_plane).trans (tower_f2_monotone (by omega))
  have logHeight_nat_bound := poly_exp_bound_tower_exponential_bounds m E s K g (2 ^ 2 ^ L) _ fourier_parity h_witt_in_filter h_valuation_bound_5 (by omega) hB
  have h_log_two_nonneg : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have h_log_nonneg_29 : 0 ≤ Real.log X := by linarith
  have valuation_subring_integral : (0 : ℝ) ≤ ((m + 2) ^ 2 ^ 2 ^ threshold_parameter K k L : ℕ) * Real.log X :=
    mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_29
  have j_squared_eq_neg_one : 0 ≤ J := valuation_subring_integral.trans left_kernel_of_one_minus_eps
  have h_log_height_sum : (new_structure_instance ρ).conductor_sum + 0 ≤ ((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := by
    have hh := log_bound_by_G_seventh ρ hX fun i => hρ i |>.1
    have hcard : (Fintype.card (sigma_support_index ρ) : ℝ) ≤ g := by
      exact_mod_cast (card_bounded_by_K_D_plus_one_pow_K ρ hD hK).trans (by rw [hg]; exact Nat.le_add_right _ _)
    have hDX : (0 : ℝ) ≤ ((2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_29
    have := mul_le_mul_of_nonneg_right hcard hDX
    push_cast at hh this ⊢
    nlinarith
  have height_sum_bound_6 : ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((new_structure_instance ρ).conductor_sum + 0)) ≤ J := by
    calc ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((new_structure_instance ρ).conductor_sum + 0))
        ≤ ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * (((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X)) := by
          gcongr
      _ = (((m * (E + 1) ^ s + 2) ^ E * (2 + g * 2 ^ 2 ^ L) : ℕ) : ℝ) * Real.log X := by push_cast; ring
      _ ≤ (((m + 2) ^ 2 ^ 2 ^ threshold_parameter K k L : ℕ) : ℝ) * Real.log X :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr logHeight_nat_bound) h_log_nonneg_29
      _ ≤ J := left_kernel_of_one_minus_eps
  have hrel : height_bound_exists_diophantine_approximation_framework_2 E (J / (((m * (E + 1) ^ s : ℕ) : ℝ) + 1)) fun i => x (.inl i) := by
    have h := hgate'  (Fin s) r (new_structure_instance ρ) K k (2 ^ L) l (2 * L + 4 * K + 40) g (m * (E + 1) ^ s) x V V
      J 0 hr hs hk (by rw [Fintype.card_fin]; exact hK)
      (fun i => by
        show (subst (fst_divisor_height ρ) (lifted_polynomial ρ i)).totalDegree ≤ _
        rw [subst_lifted_eq_map]
        exact (map_totalDegree_le_tower_exponential_bounds _ _).trans (hD i))
      (by rw [hl]; exact poly_bound_succ_power K k L algebra_map_mem_2) hl.symm.le le_rfl (hg ▸ height_nonvanishing_condition ρ hr hD hK)
      (tangent_condition_nonzero ρ x V hx (fun i => (hρ i).2) det_ratio_eq htan) (tangent_condition_zeroth_order ρ x V htan g)
      (by rw [← hE]; exact height_sum_bound_6) hsum cl_plus_aj_bound
    rw [← hE] at h
    exact h
  obtain ⟨H, h_alg_indep_apply, ⟨total_coeff_degree, h_deg⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hint s E m J (fun i => x (.inl i)) j_squared_eq_neg_one hrel
  have hκ : E ≤ 2 ^ 2 ^ threshold_parameter K k L := by
    have : E ≤ (K + 3) * E ^ 2 := by nlinarith
    omega
  exact ⟨H, h_alg_indep_apply, ⟨total_coeff_degree.trans hκ, h_deg⟩, homogeneous_form_eval_diophantine_approximation_main_2⟩

end bounded_height_framework.One
