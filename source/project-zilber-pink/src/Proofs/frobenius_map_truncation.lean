module
public import Proofs.witt_vector_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices.teichmuller_lift_norm_bounds
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure bounded_height_framework.height_bound_implications.subalgebra_extension_existence bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.rational_point_def (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework.height_bound_implications.Core (matrix_system_scalar)
open Fintype (card)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
lemma frobenius_map_X {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    linear_combination_of_evaluations p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ :=
  MvPolynomial.aeval_X _ _

omit [Fact p.Prime] in
lemma frobenius_map_C {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (s : S) :
    linear_combination_of_evaluations p m J (C s : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) = C s :=
  MvPolynomial.aeval_C _ _

lemma frobenius_map_composition_teichmuller_lift_norm_bounds {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S] [CharP S p]
    (J : ι → κ → S) (B : κ → μ → S) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) :
    linear_combination_of_evaluations p m B (linear_combination_of_evaluations p m J P) = linear_combination_of_evaluations p m (fun l a => ∑ k, J l k * B k a) P := by
  have : ExpChar S p := ExpChar.prime (Fact.out)
  have h : (linear_combination_of_evaluations p m B).comp (linear_combination_of_evaluations p m J) = linear_combination_of_evaluations p m (fun l a => ∑ k, J l k * B k a) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, frobenius_map_X, frobenius_map_X, map_sum]
    simp only [map_mul, frobenius_map_C, sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [frobenius_map_X]
    simp only [Finset.mul_sum]
  exact congrArg (fun φ => φ P) h

omit [Fact p.Prime] in
lemma ring_hom_commutes_with_bilinear_sum {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (J : ι → κ → S) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) :
    (linear_combination_of_evaluations p m J P).map f = linear_combination_of_evaluations p m (fun l k => f (J l k)) (P.map f) := by
  have h : (MvPolynomial.map f).comp (linear_combination_of_evaluations p m J).toRingHom =
      (linear_combination_of_evaluations p m (fun l k => f (J l k))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, frobenius_map_C,
        MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, frobenius_map_X,
        MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (MvPolynomial.map_X _ _)
  exact congrArg (fun φ => φ P) h

lemma ev_commutes_with_alg_hom_graded_ideal_witt_constructions {ι K S S' : Type} [CommRing K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (z : triplet_structure p ι S) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    f (ev K dep z Q) = ev K dep (triplet_structure.map (f : S →+* S') z) Q := by
  simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

lemma ring_hom_aeval_commute_algebraic_number_theory_minkowski {ι K S S' : Type} [Field K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] (f : S →ₐ[K] S') (x : triplet_structure p ι S) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    (shift p m x Q).map (f : S →+* S') = shift p m (triplet_structure.map (f : S →+* S') x) Q := by
  have h := ev_commutes_with_alg_hom_graded_ideal_witt_constructions (MvPolynomial.mapAlgHom (σ := tree_node_tree_pullback_submodule fun _ : ι => m + 1) f)
    (triplet_structure.map (C : S →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) x + teichm_ller_lift p _ S) Q
  rw [MvPolynomial.mapAlgHom_apply] at h
  have hz : triplet_structure.map ((MvPolynomial.mapAlgHom (σ := tree_node_tree_pullback_submodule fun _ : ι => m + 1) f :
      main_hypotheses_bundle_automorphic_transfer_framework_2 S (fun _ : ι => m + 1) →ₐ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 S' fun _ : ι => m + 1) :
      main_hypotheses_bundle_automorphic_transfer_framework_2 S (fun _ : ι => m + 1) →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S' fun _ : ι => m + 1)
      (triplet_structure.map (C : S →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) x + teichm_ller_lift p _ S) =
      triplet_structure.map (C : S' →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S' fun _ : ι => m + 1) (triplet_structure.map (f : S →+* S') x) + teichm_ller_lift p _ S' := by
    funext l
    simp only [triplet_structure.map, Pi.add_apply, map_add]
    congr 1
    · refine WittVector.ext fun j => ?_
      simp [WittVector.map_coeff]
    · refine WittVector.ext fun j => ?_
      simp only [WittVector.map_coeff, entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift, WittVector.coeff_mk]
      split_ifs
      · exact MvPolynomial.map_X _ _
      · simp
  unfold shift
  rw [h, hz]

omit [Fact p.Prime] in
lemma truncation_commutes_with_ring_hom {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (w : ℕ)
    (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) : (index_var p m w P).map f = index_var p m w (P.map f) := by
  classical
  ext a
  simp only [index_var, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

omit [Fact p.Prime] in
lemma map_matrix_interval_module_maps {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {w : ℕ}
    {P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1} (h : weighted_homogeneous_support_condition p m w P) : weighted_homogeneous_support_condition p m w (P.map f) :=
  fun a ha => h a (support_map_subset f P ha)

lemma shift_well_defined_on_l {ι K S : Type} [Field K] [CommRing S] [Algebra K S] {x y : triplet_structure p ι S}
    (h : ∀ l, ∀ j < m + 1, (x l).coeff j = (y l).coeff j) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    shift p m x Q = shift p m y Q := by
  unfold shift
  congr 1
  apply entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.eval_congr_on_vars
  intro l
  simp only [Pi.add_apply, map_add]
  congr 1
  ext i
  simp only [triplet_structure.map, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [h l i i.2]

omit [Fact p.Prime] in
lemma coeff_of_ghost_component {ι S : Type} [CommRing S] (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) :
    (entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift p (fun _ : ι => m + 1) S v.1.1).coeff v.1.2 = X v := by
  unfold entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.teichm_ller_lift
  simp only [WittVector.coeff_mk, v.2, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
lemma ev_monomial_one_eq_monomial {ι K S : Type} [Field K] [CommRing S] [Algebra K S]
    (I : spanning_communicator_condition fun _ : ι => m + 1) :
    ev K _ (teichm_ller_lift p (fun _ : ι => m + 1) S) (monomial I (1 : K)) = monomial I 1 := by
  rw [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, aeval_monomial, monomial_eq, map_one, one_mul, C_1, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (· ^ I v) (coeff_of_ghost_component (p := p) v)

lemma shift_coeff_derivative {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : triplet_structure p ι S)
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (a : spanning_communicator_condition fun _ : ι => m + 1) :
    (shift p m x Q).coeff a = ev K _ x (D p K a Q) := by
  classical
  have key := ev_add_eq_sum_D (triplet_structure.map (C : S →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) x) (teichm_ller_lift p _ S) Q
    (subset_refl _)
  have hC : ∀ I, ev K _ (triplet_structure.map (C : S →+* main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) x) (D p K I Q) =
      C (ev K _ x (D p K I Q)) := by
    intro I
    simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev]
    rw [← MvPolynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1
  rw [shift, key, coeff_sum]
  simp_rw [hC, ev_monomial_one_eq_monomial, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [d_eq_coeff_of, h, map_zero]

lemma shift_support_degree_bound {ι K S : Type} [Field K] [CommRing S] [Algebra K S] [DecidableEq ι]
    (x : triplet_structure p ι S) (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) :
    ∀ a ∈ (shift p m x Q).support, ∃ b ∈ Q.support, ∀ l, iterated_power_tower_bounded_height_finiteness p a l ≤ iterated_power_tower_bounded_height_finiteness p b l := by
  intro a ha
  rw [mem_support_iff, shift_coeff_derivative] at ha
  have hD : D p K a Q ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨a', ha'⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  obtain ⟨b, hb, hbt⟩ := derivation_support_bound ha'
  exact ⟨b, hb, fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _⟩

lemma coeff_eq_constant_coeff_of_derivative {ι K : Type} [Field K] (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι)
    (a : spanning_communicator_condition fun _ : ι => m + 1) : Q.coeff a = constantCoeff (D p K a Q) := by
  have h1 : shift p m (0 : triplet_structure p ι K) Q = Q := by
    have h0 : triplet_structure.map (C : K →+* main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1) (0 : triplet_structure p ι K) + teichm_ller_lift p _ K =
        teichm_ller_lift p _ K := by
      funext l
      simp [triplet_structure.map]
    rw [shift, h0]
    conv_rhs => rw [← AlgHom.id_apply (R := K) Q, ← aeval_X_left]
    simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev]
    congr 2
    funext v
    exact coeff_of_ghost_component v
  have h2 := shift_coeff_derivative (p := p) (m := m) (0 : triplet_structure p ι K) Q a
  rw [h1] at h2
  rw [h2]
  simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, WittVector.zero_coeff, Pi.zero_apply]
  rw [← eval_zero, ← coe_aeval_eq_eval]
  rfl

omit [Fact p.Prime] in
lemma iterate_extensive {ι : Type} [DecidableEq ι] (a : spanning_communicator_condition fun _ : ι => m + 1)
    (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1) : a v * p ^ v.1.2 ≤ iterated_power_tower_bounded_height_finiteness p a v.1.1 := by
  classical
  rw [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum]
  by_cases boolean_component_weight : v ∈ a.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => a u • (if u.1.1 = v.1.1 then
      p ^ u.1.2 else 0)) (fun _ _ => Nat.zero_le _) boolean_component_weight)
    simp
  · rw [Finsupp.notMem_support_iff.mp boolean_component_weight, zero_mul]
    exact Nat.zero_le _

lemma shift_nonzero_witness_exists {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : triplet_structure p ι Ω)
    (Q : local_chart_data_theta_series_lie_algebra K (m + 1) ι) (hQ : Q ≠ 0) :
    ∃ w, weighted_homogeneous_support_condition p m w (shift p m x Q) ∧ index_var p m w (shift p m x Q) ≠ 0 := by
  classical
  have kernel_nonzero : shift p m x Q ≠ 0 := by
    have hs : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
    obtain ⟨t, ht⟩ := Finset.exists_maximal (hs.image (iterated_power_tower_bounded_height_finiteness p))
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht.1
    have hsupp : ∀ a' ∈ (D p K I Q).support, a' = 0 := by
      intro a' ha'
      obtain ⟨b, hb, hbt⟩ := derivation_support_bound ha'
      have hle : iterated_power_tower_bounded_height_finiteness p I ≤ iterated_power_tower_bounded_height_finiteness p b := fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _
      have independent_on_Z := ht.2 (Finset.mem_image_of_mem _ hb) hle
      have hz : ∀ l, iterated_power_tower_bounded_height_finiteness p a' l = 0 := by
        intro l
        have h1 := independent_on_Z l
        rw [hbt, Pi.add_apply] at h1
        exact Nat.le_zero.mp (add_le_iff_nonpos_left.mp h1)
      ext v
      by_contra boolean_component_weight
      have h1 := iterate_extensive (p := p) a' v
      rw [hz] at h1
      have : 0 < a' v * p ^ v.1.2 :=
        Nat.mul_pos (Nat.pos_of_ne_zero boolean_component_weight) (pow_pos (Fact.out : p.Prime).pos _)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at boolean_component_weight
      omega
    have h_irred_poly : D p K I Q = C (Q.coeff I) := by
      ext a
      rw [coeff_C]
      split_ifs with h
      · subst h
        rw [coeff_eq_constant_coeff_of_derivative (p := p) (m := m) Q I, constantCoeff_eq]
      · by_contra hc
        exact h (hsupp a (mem_support_iff.mpr hc)).symm
    intro h0
    have h1 : (shift p m x Q).coeff I = 0 := by rw [h0, poly_radius_coeff_zero]
    rw [shift_coeff_derivative, h_irred_poly] at h1
    simp only [entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev, aeval_C] at h1
    exact (mem_support_iff.mp hI) ((map_eq_zero_iff _ (algebraMap K Ω).injective).mp h1)
  have hs : (shift p m x Q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp kernel_nonzero)
  obtain ⟨a₀, ha₀, exists_orthogonal_nilpotent_element⟩ := (shift p m x Q).support.exists_min_image
    (Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => finsupp_p_weight p m v.1.2)) hs
  refine ⟨Finsupp.weight (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => finsupp_p_weight p m v.1.2) a₀,
    fun a ha => exists_orthogonal_nilpotent_element a ha, fun h => ?_⟩
  have h1 := congrArg (fun F : main_hypotheses_bundle_automorphic_transfer_framework_2 Ω (fun _ : ι => m + 1) => F.coeff a₀) h
  simp only [poly_radius_coeff_zero] at h1
  rw [index_var, coeff_weightedHomogeneousComponent] at h1
  simp only [↓reduceIte] at h1
  exact mem_support_iff.mp ha₀ h1

omit [Fact p.Prime] in
lemma sum_weight_eq_finsupp_weight {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (a : spanning_communicator_condition dep)
    (U : Finset ι) :
    ∑ k ∈ U, iterated_power_tower_bounded_height_finiteness p a k =
      Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => if v.1.1 ∈ U then p ^ v.1.2 else 0) a := by
  simp only [iterated_power_tower_bounded_height_finiteness, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]

omit [Fact p.Prime] in
lemma weight_single_eq {τ : Type} (ω : τ → ℕ) (v : τ) :
    Finsupp.weight ω (Finsupp.single v 1) = ω v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

lemma weight_product_bound_teichmuller_lift_norm_bounds {τ S : Type} [CommRing S] (ω : τ → ℕ) {F G : MvPolynomial τ S}
    {c d : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c)
    (hG : ∀ a ∈ G.support, Finsupp.weight ω a ≤ d) :
    ∀ a ∈ (F * G).support, Finsupp.weight ω a ≤ c + d := by
  classical
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [map_add]
  exact add_le_add (hF y hy) (hG z hz)

lemma weight_pow_bound {τ S : Type} [CommRing S] (ω : τ → ℕ) {F : MvPolynomial τ S}
    {c : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c) (n : ℕ) :
    ∀ a ∈ (F ^ n).support, Finsupp.weight ω a ≤ n * c := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    have := weight_product_bound_teichmuller_lift_norm_bounds ω ih hF a ha
    linarith [this, show (n + 1) * c = n * c + c by ring]

lemma weight_finprod_bound {τ S α : Type} [CommRing S] (ω : τ → ℕ) (s : Finset α)
    (F : α → MvPolynomial τ S) (c : α → ℕ) (hF : ∀ i ∈ s, ∀ a ∈ (F i).support,
      Finsupp.weight ω a ≤ c i) :
    ∀ a ∈ (∏ i ∈ s, F i).support, Finsupp.weight ω a ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | insert j s hj ih =>
    intro a ha
    rw [Finset.prod_insert hj] at ha
    rw [Finset.sum_insert hj]
    exact weight_product_bound_teichmuller_lift_norm_bounds ω (hF j (Finset.mem_insert_self j s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)) a ha

lemma jacobian_determinant_weight_bound {ι κ S : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing S] (J : ι → κ → S) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) (U : Finset κ) (V : Finset ι)
    (hUV : ∀ l k, k ∈ U → J l k ≠ 0 → l ∈ V) :
    ∀ a ∈ (linear_combination_of_evaluations p m J P).support, ∃ b ∈ P.support, ∑ k ∈ U, iterated_power_tower_bounded_height_finiteness p a k ≤ ∑ l ∈ V, iterated_power_tower_bounded_height_finiteness p b l := by
  classical
  set tree_node_map : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) → ℕ := fun v => if v.1.1 ∈ U then p ^ v.1.2 else 0
  set tree_node_val : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 ∈ V then p ^ v.1.2 else 0
  have hX : ∀ v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1), ∀ a ∈ (linear_combination_of_evaluations p m J (X v)).support,
      Finsupp.weight tree_node_map a ≤ tree_node_val v := by
    intro v a ha
    simp only [linear_combination_of_evaluations, aeval_X] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (support_sum ha)
    have hk' := support_mul _ _ hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hk'
    rw [C_apply] at hy
    have hy0 : y = 0 := Finset.mem_singleton.mp (support_monomial_subset hy)
    change z ∈ (monomial (Finsupp.single _ 1) (1 : S)).support at hz
    have norm_nonneg_z := Finset.mem_singleton.mp (support_monomial_subset hz)
    subst hy0; subst norm_nonneg_z
    rw [zero_add]
    erw [weight_single_eq]
    simp only [tree_node_map, tree_node_val]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 (hUV _ _ h1 fun h0 => ?_)
      rw [h0, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)), C_0, zero_mul] at hk
      simp at hk
    · exact Nat.zero_le _
    · exact le_rfl
  have h_nat_degree_bound_3 : ∀ (b : spanning_communicator_condition fun _ : ι => m + 1) (c : S), ∀ a ∈ (linear_combination_of_evaluations p m J (monomial b c)).support,
      Finsupp.weight tree_node_map a ≤ Finsupp.weight tree_node_val b := by
    intro b c a ha
    simp only [linear_combination_of_evaluations, aeval_monomial] at ha
    have h1 : ∀ a ∈ (algebraMap S (main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : κ => m + 1) c).support, Finsupp.weight tree_node_map a ≤ 0 := by
      intro a ha
      rw [MvPolynomial.algebraMap_eq, C_apply] at ha
      rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
    have h2 := weight_finprod_bound tree_node_map b.support (fun v => (linear_combination_of_evaluations p m J (X v)) ^ b v) (fun v => b v * tree_node_val v)
      (fun v _ => weight_pow_bound tree_node_map (hX v) (b v))
    have := weight_product_bound_teichmuller_lift_norm_bounds tree_node_map h1 (by simpa [Finsupp.prod, linear_combination_of_evaluations] using h2) a ha
    rw [zero_add] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  intro a ha
  rw [as_sum P, map_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, ?_⟩
  rw [sum_weight_eq_finsupp_weight, sum_weight_eq_finsupp_weight]
  exact h_nat_degree_bound_3 b _ a hab

lemma weight_one_eval_formula {ι : Type} [Fintype ι] [DecidableEq ι] (I : spanning_communicator_condition fun _ : ι => m + 1) :
    degree_2 p (1 : ι → ℝ) I = ((∑ i, iterated_power_tower_bounded_height_finiteness p I i : ℕ) : ℝ) / (p : ℝ) ^ m := by
  rw [show (∑ i, iterated_power_tower_bounded_height_finiteness p I i) = ∑ i ∈ Finset.univ, iterated_power_tower_bounded_height_finiteness p I i from rfl, sum_weight_eq_finsupp_weight]
  simp only [degree_2, dvd_map, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul,
    Finset.mem_univ, ite_true, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [nsmul_eq_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring

lemma aeval_preserves_weighted_homogeneity_teichmuller_lift_norm_bounds {σ τ R : Type} [CommSemiring R] {w : σ → ℕ}
    {w' : τ → ℕ} (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v))
    {F : MvPolynomial σ R} {n : ℕ} (hF : IsWeightedHomogeneous w F n) :
    IsWeightedHomogeneous w' (aeval g F) n := by
  classical
  rw [F.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  rw [aeval_monomial, Finsupp.prod]
  have ha' : Finsupp.weight w a = n := hF (mem_support_iff.mp ha)
  have h := (IsWeightedHomogeneous.prod a.support (fun i => g i ^ a i) (fun i => a i • w i)
    (fun i _ => (hg i).pow (a i))).C_mul (F.coeff a)
  convert h using 1
  · rw [algebraMap_eq]
  · rw [← ha', Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
lemma jacobian_of_scaled_poly_weight {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (w : ℕ)
    (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : ι => m + 1) :
    ∀ a ∈ (linear_combination_of_evaluations p m J (index_var p m w P)).support,
      Finsupp.weight (fun v => finsupp_p_weight p m v.1.2) a = w := by
  intro a ha
  have hom := aeval_preserves_weighted_homogeneity_teichmuller_lift_norm_bounds
    (w := fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => finsupp_p_weight p m v.1.2)
    (w' := fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => finsupp_p_weight p m v.1.2)
    (fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1))
    (fun v => by
      apply IsWeightedHomogeneous.sum
      intro k _
      have h := (isWeightedHomogeneous_C
        (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => finsupp_p_weight p m v.1.2) (J v.1.1 k ^ p ^ v.1.2)).mul
        (isWeightedHomogeneous_X S (fun v : tree_node_tree_pullback_submodule (fun _ : κ => m + 1) => finsupp_p_weight p m v.1.2)
          (⟨(k, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : κ => m + 1))
      rw [zero_add] at h
      exact h)
    (weightedHomogeneousComponent_isWeightedHomogeneous w P)
  exact hom (mem_support_iff.mp ha)

def equiv_reindex_mvdic (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    tree_node_tree_pullback_submodule (fun _ : μ => m + 1) → tree_node_tree_pullback_submodule (fun _ : ν => m + 1) :=
  fun v => ⟨(e v.1.1, v.1.2), v.2⟩

lemma equiv_reindex_mvdic_injective (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Function.Injective (equiv_reindex_mvdic m e) := by
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun z => z.1) h
  simp only [equiv_reindex_mvdic, Prod.mk.injEq] at h'
  exact Prod.ext (e.injective h'.1) h'.2

omit [Fact p.Prime] in
lemma jacobian_rename_commutes {μ ν S : Type} [Fintype μ] [Fintype ν] [CommRing S] (e : μ ≃ ν)
    (a : μ → μ → S) (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : μ => m + 1) :
    linear_combination_of_evaluations p m (fun i j => a (e.symm i) (e.symm j)) (rename (equiv_reindex_mvdic m e) P) =
      rename (equiv_reindex_mvdic m e) (linear_combination_of_evaluations p m a P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  simp only [linear_combination_of_evaluations, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul, rename_C]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · simp [equiv_reindex_mvdic]
  · exact (rename_X (R := S) (equiv_reindex_mvdic m e) (⟨(k, v.1.2), v.2⟩ : tree_node_tree_pullback_submodule fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
lemma map_domain_component_extraction {μ ν : Type} [DecidableEq μ] [DecidableEq ν] (e : μ ≃ ν)
    (I : spanning_communicator_condition fun _ : μ => m + 1) (i : μ) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.mapDomain (equiv_reindex_mvdic m e) I) (e i) = iterated_power_tower_bounded_height_finiteness p I i := by
  unfold iterated_power_tower_bounded_height_finiteness
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [equiv_reindex_mvdic]

lemma diagonal_matrix_coeff_formula (hT : triangular_matrix_determinant_coefficient_number_field_approximation_and_witt_vectors) {μ : Type} [Fintype μ] [DecidableEq μ] {n : ℕ}
    (e : μ ≃ Fin n) {S : Type} [CommRing S] (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : μ => m + 1)
    (I : spanning_communicator_condition fun _ : μ => m + 1) (a : μ → μ → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => iterated_power_tower_bounded_height_finiteness p I' (e.symm i)) ≤
      toLex (fun i => iterated_power_tower_bounded_height_finiteness p I (e.symm i)))
    (ha : ∀ i j, e j < e i → a i j = 0) :
    (linear_combination_of_evaluations p m a P).coeff I = (∏ i, a i i ^ iterated_power_tower_bounded_height_finiteness p I i) * P.coeff I := by
  classical
  have h_const_apply : ∀ J : spanning_communicator_condition fun _ : μ => m + 1,
      iterated_power_tower_bounded_height_finiteness p (Finsupp.mapDomain (equiv_reindex_mvdic m e) J) = fun i => iterated_power_tower_bounded_height_finiteness p J (e.symm i) := by
    intro J
    funext i
    simpa using map_domain_component_extraction (p := p) e J (e.symm i)
  have key := hT p m n S (rename (equiv_reindex_mvdic m e) P) (Finsupp.mapDomain (equiv_reindex_mvdic m e) I)
    (fun i j => a (e.symm i) (e.symm j)) ?_ ?_
  · rw [jacobian_rename_commutes, coeff_rename_mapDomain _ (equiv_reindex_mvdic_injective m e),
      coeff_rename_mapDomain _ (equiv_reindex_mvdic_injective m e)] at key
    rw [key]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [map_domain_component_extraction]
  · intro I' hI'
    rw [support_rename_of_injective (equiv_reindex_mvdic_injective m e), Finset.mem_image] at hI'
    obtain ⟨J, left_kernel_of_one_minus_eps, rfl⟩ := hI'
    rw [h_const_apply, h_const_apply]
    exact hI J left_kernel_of_one_minus_eps
  · intro i j hij
    apply ha
    simpa using hij

lemma fin_sum_fin_coeff_formula (hT : triangular_matrix_determinant_coefficient_number_field_approximation_and_witt_vectors) {r' r : ℕ} {S : Type} [CommRing S]
    (P : main_hypotheses_bundle_automorphic_transfer_framework_2 S fun _ : Fin r' ⊕ Fin r => m + 1) (I : spanning_communicator_condition fun _ : Fin r' ⊕ Fin r => m + 1)
    (a : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => iterated_power_tower_bounded_height_finiteness p I' (finSumFinEquiv.symm i)) ≤
      toLex (fun i => iterated_power_tower_bounded_height_finiteness p I (finSumFinEquiv.symm i)))
    (ha : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → a i j = 0) :
    (linear_combination_of_evaluations p m a P).coeff I = (∏ i, a i i ^ iterated_power_tower_bounded_height_finiteness p I i) * P.coeff I :=
  diagonal_matrix_coeff_formula hT finSumFinEquiv P I a hI ha


end Helpers

end bounded_height_framework.V.four_distinct_indices.teichmuller_lift_norm_bounds
