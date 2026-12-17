import Proofs.valuation_height_bounds_13

set_option autoImplicit false
noncomputable section
namespace valuation_height_framework.unit_group_valuation_control
open E291425 reduction_valuation_roth derivation_approximation_framework Set Filter
section points
variable {R E ι : Type} [Field R] [Field E] {G G' : Finset R} {p : R → E}
theorem mono (h : valuation_ring_structure ℤ G p) (s : G' ⊆ G) : valuation_ring_structure ℤ G' p := by
  obtain ⟨φ, e⟩ := h
  refine ⟨φ.comp (Subalgebra.inclusion (Algebra.adjoin_mono (Finset.coe_subset.2 s))), fun a => ?_⟩
  rw [AlgHom.comp_apply, e, Subalgebra.coe_inclusion]
def good_data_structure_galois_lattice_torsion (G : Finset R) : Submonoid R where
  carrier := {g | g ∈ Algebra.adjoin ℤ (G : Set R) ∧ g⁻¹ ∈ Algebra.adjoin ℤ (G : Set R)}
  mul_mem' h h' := ⟨mul_mem h.1 h'.1, by rw [mul_inv]; exact mul_mem h.2 h'.2⟩
  one_mem' := ⟨one_mem _, by rw [inv_one]; exact one_mem _⟩
theorem hom (h : valuation_ring_structure ℤ G p) : p 0 = 0 ∧ p 1 = 1 ∧ (∀ a ∈ good_data_structure_galois_lattice_torsion G, ∀ b ∈ good_data_structure_galois_lattice_torsion G, p (a * b) = p a * p b) ∧ (∀ a ∈ good_data_structure_galois_lattice_torsion G, ∀ n : ℕ, p (a ^ n) = p a ^ n) ∧ ∀ a ∈ good_data_structure_galois_lattice_torsion G, a ≠ 0 → p a ≠ 0 := by
  obtain ⟨φ, e⟩ := h
  have m : ∀ a ∈ Algebra.adjoin ℤ (G : Set R), ∀ b ∈ Algebra.adjoin ℤ (G : Set R), p (a * b) = p a * p b := fun a ha b hb =>
    (e (⟨a, ha⟩ * ⟨b, hb⟩)).symm.trans ((map_mul φ _ _).trans (congrArg₂ (· * ·) (e _) (e _)))
  have o : p 1 = 1 := (e 1).symm.trans (map_one φ)
  exact ⟨(e 0).symm.trans (map_zero φ), o, fun a ha b hb => m a ha.1 b hb.1, fun a ha n => (e (⟨a, ha.1⟩ ^ n)).symm.trans ((map_pow φ _ _).trans (congrArg (· ^ n) (e _))),
    fun a ha n => left_ne_zero_of_mul_eq_one (b := p a⁻¹) (by rw [← m a ha.1 _ ha.2, mul_inv_cancel₀ n, o])⟩
theorem finite_set_contained_in_adjoin_units {Z : Set R} (h : Z.Finite) (G₀ : Finset R) : ∃ G, G₀ ⊆ G ∧ ∀ a ∈ Z, a ∈ good_data_structure_galois_lattice_torsion G := by
  classical
  exact ⟨G₀ ∪ (h.toFinset ∪ h.toFinset.image (·⁻¹)), Finset.subset_union_left, fun a m => ⟨Algebra.subset_adjoin (by simp [m]), Algebra.subset_adjoin (by simp [m])⟩⟩
theorem swap_sum_components (valuation_comap_is_equiv_valuation_power_discriminant_bounds : valuation_subring_correspondence_valuation_height_framework) (h : valuation_ring_structure ℤ G p) {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation E Γ) : ∃ O : ValuationSubring R,
    ∀ a ∈ good_data_structure_galois_lattice_torsion G, ∀ b ∈ good_data_structure_galois_lattice_torsion G, O.valuation a ≤ O.valuation b ↔ w (p a) ≤ w (p b) := by
  obtain ⟨O, e⟩ := valuation_comap_is_equiv_valuation_power_discriminant_bounds R E G p w.valuationSubring h
  obtain ⟨z, -, -, -, n⟩ := hom h
  refine ⟨O, fun a ha b hb => ?_⟩
  rcases eq_or_ne b 0 with rfl | index_three
  · rw [z, map_zero, map_zero, le_zero_iff, le_zero_iff, map_eq_zero, map_eq_zero]
    exact ⟨fun u => u ▸ z, fun u => by_contra fun v => n a ha v u⟩
  · exact (e a ha.1 b hb.1 (n b hb index_three)).trans (w.isEquiv_valuation_valuationSubring _ _).symm
theorem ring_equiv_agrees_on_adjoin {Z : Set R} (h : Z.Finite) : ∃ Y : Finset R, ∀ O O' : ValuationSubring R, (∀ y ∈ Y, y ∈ O ↔ y ∈ O') →
    ∀ a ∈ Z, ∀ b ∈ Z, O.valuation a ≤ O.valuation b ↔ O'.valuation a ≤ O'.valuation b := by
  refine ⟨(h.image2 (· / ·) h).toFinset, fun O O' e a ha b hb => ?_⟩
  rcases eq_or_ne b 0 with rfl | index_three
  · simp
  have r : ∀ O : ValuationSubring R, O.valuation a ≤ O.valuation b ↔ a / b ∈ O := fun O => by
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 index_three))]
  rw [r, r, e _ ((Finite.mem_toFinset _).2 (mem_image2_of_mem ha hb))]
theorem valuation_comap_exists_bound [Fintype ι] [Nonempty ι] (O : ValuationSubring R) (y : ι → R) : ∃ i, value_group_of_family O y = O.valuation (y i) :=
  (Finset.exists_mem_eq_sup _ Finset.univ_nonempty _).imp fun _ h => h.2
theorem exp_linear_map (compact_set_of_matrices : jordan_decomposition_limit) {Ω B σ κ : Type} [Field Ω] [CharZero Ω] [Algebra Ω R] [Finite ι] [Finite σ] [Fintype κ] (J : Set ι) (x : ι → R) (u : B → σ → R) (F : R) (W : B → κ → R)
    (h : ∀ O, Over Ω O → ∃ β, (exists_nonvanishing_homogeneous J O.valuation x → ∀ j, O.valuation (u β j) = 1) ∧ ∃ l, O.valuation F ≤ O.valuation (W β l)) : ∃ (U : Finset B) (T : Finset Ω),
      ∀ O : ValuationSubring R, ∃ β ∈ U, ((∀ c ∈ T, algebraMap Ω R c ∈ O) → exists_nonvanishing_homogeneous J O.valuation x → ∀ j, O.valuation (u β j) = 1) ∧
        ∃ c, (c = 1 ∨ c ∈ T) ∧ ∃ l, O.valuation F ≤ O.valuation (algebraMap Ω R c * W β l) := by
  classical
  obtain ⟨U, T, a⟩ := (compact_set_of_matrices Ω R).1 B _ (fun β => (ring_equiv_agrees_on_adjoin ((((finite_range x).union (finite_range (u β))).union (finite_range (W β))).insert F |>.insert 1)).imp fun Y e O O' y q =>
    ⟨fun o j => by
      have := q.1 (o.imp fun i w => ⟨w.1, fun l => (e O O' y _ (by simp) _ (by simp)).2 (w.2 l)⟩) j
      rw [← map_one O.valuation] at this
      rw [← map_one O'.valuation]
      exact le_antisymm ((e O O' y _ (by simp) _ (by simp)).1 this.le) ((e O O' y _ (by simp) _ (by simp)).1 this.ge),
    q.2.imp fun l w => (e O O' y _ (by simp) _ (by simp)).1 w⟩) h
  obtain ⟨T', b⟩ := (compact_set_of_matrices Ω R).2 (U × κ) (fun q => W q.1 q.2) F fun O o => by
    obtain ⟨β, m, -, l, w⟩ := a O fun c _ => o c
    exact w.trans (Finset.le_sup (f := fun q : U × κ => O.valuation (W q.1 q.2)) (Finset.mem_univ (⟨β, m⟩, l)))
  obtain ⟨β₀, m₀, -, l₀, -⟩ := a ⊤ fun _ _ => ValuationSubring.mem_top _
  have : Nonempty (U × κ) := ⟨⟨β₀, m₀⟩, l₀⟩
  refine ⟨U, T ∪ T', fun O => ?_⟩
  by_cases o : ∀ c ∈ T, algebraMap Ω R c ∈ O
  · obtain ⟨β, m, q, l, w⟩ := a O o
    exact ⟨β, m, fun _ => q, 1, .inl rfl, l, by rwa [map_one, one_mul]⟩
  obtain ⟨q, e⟩ := valuation_comap_exists_bound O fun q : U × κ => W q.1 q.2
  obtain ⟨c, c1, c2⟩ : ∃ c, (c = 1 ∨ c ∈ T ∪ T') ∧ derivation_approximation_framework.ht (fun c : T' => algebraMap Ω R c) O ≤ O.valuation (algebraMap Ω R c) := by
    rcases le_total (value_group_of_family O fun c : T' => algebraMap Ω R c) 1 with w | w
    · exact ⟨1, .inl rfl, by rw [map_one, map_one]; exact max_le le_rfl w⟩
    obtain ⟨c, -⟩ := (Finset.le_sup_iff (zero_lt_one' O.ValueGroup)).1 w
    have : Nonempty T' := ⟨c⟩
    obtain ⟨c, e⟩ := valuation_comap_exists_bound O fun c : T' => algebraMap Ω R c
    exact ⟨c, .inr (Finset.mem_union_right _ c.2), max_le (w.trans e.le) e.le⟩
  exact ⟨q.1, q.1.2, fun w => (o fun c m => w c (Finset.mem_union_left _ m)).elim, c, c1, q.2, (b O).trans (by rw [map_mul, e]; exact mul_le_mul_left c2 _)⟩
end points
section forall_transfer
variable {k E B σ ι α β τ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E] [Fintype ι] [Fintype α] [Fintype β]
theorem lie_tangent_space {f : τ → ℤ} (h : (Function.support f).Finite) : ∀ᶠ S : Finset τ in atTop, ∑ᶠ v, f v = ∑ v ∈ S, f v :=
  (eventually_ge_atTop h.toFinset).mono fun _ hS => finsum_eq_sum_of_support_subset f fun _ ratio_le_sum_cross => hS (h.mem_toFinset.2 ratio_le_sum_cross)
omit [IsAlgClosed k] [CharZero k] [transcendental_extension_class_derivation_conductor_valuation k E] in
theorem valuation_inequality_from_power_bound (v : surjective_valuation_structure k E) {F x₀ c j : E} {a : α → E} {x : ι → E} {l : α} {i : ι} {A m : ℕ} (ackermann_13 : F ≠ 0) (x0 : x₀ ≠ 0) (e_two_arg_function : 0 < A)
    (h : v.val (F ^ A * x₀) ≤ v.val (c * ((a l * j ^ m) ^ A * x i))) : v.to_fin_conversion c + (A * (v.neg_log_sup_val a + m * v.to_fin_conversion j) + v.neg_log_sup_val x) ≤ A * v.to_fin_conversion F + v.to_fin_conversion x₀ := by
  have n := mul_ne_zero (pow_ne_zero A ackermann_13) x0
  have n' : c * ((a l * j ^ m) ^ A * x i) ≠ 0 := fun z => n (by rwa [z, map_zero, le_zero_iff, map_eq_zero] at h)
  obtain ⟨n1, real_combined_power_bound⟩ := mul_ne_zero_iff.1 n'
  obtain ⟨degree_triple, square_cubic_bound⟩ := mul_ne_zero_iff.1 real_combined_power_bound
  obtain ⟨triple_product_cubic_bound, product_bound_cubic_analytic_iteration_bounds⟩ := mul_ne_zero_iff.1 (ne_zero_pow e_two_arg_function.ne' degree_triple)
  rw [v.maps_to_val_eq n, v.maps_to_val_eq n', WithZero.exp_le_exp, neg_le_neg_iff, v.valuation_mul_valuation_padic_norm_relations n1 real_combined_power_bound, v.valuation_mul_valuation_padic_norm_relations degree_triple square_cubic_bound, v.valuation_mul_valuation_padic_norm_relations (pow_ne_zero A ackermann_13) x0, v.order_of_power_lower_bound, v.order_of_power_lower_bound, v.valuation_mul_valuation_padic_norm_relations triple_product_cubic_bound product_bound_cubic_analytic_iteration_bounds, v.order_of_power_lower_bound] at h
  have a1 := mul_le_mul_of_nonneg_left ((v.le_valuation_iff_int triple_product_cubic_bound).1 (v.val_of_apply_le_val_of a l)) (Int.natCast_nonneg A)
  have a2 := (v.le_valuation_iff_int square_cubic_bound).1 (v.val_of_apply_le_val_of x i)
  linarith
theorem advance_and_pair [Finite B] [Finite σ] {J : Set ι} {x : ι → E} {j₀ : ι} (hj : j₀ ∈ J) (x0 : x j₀ ≠ 0) (f : β → E) (a : α → E) (j : B → E) (u : B → σ → E) (T : Finset τ) (c : τ → E)
    (A m : ℕ) (b : surjective_valuation_structure k E → B) (h : ∀ v : surjective_valuation_structure k E, ((∀ t ∈ T, 0 ≤ v.to_fin_conversion (c t)) → exists_nonvanishing_homogeneous J v.val x → ∀ i, v.to_fin_conversion (u (b v) i) = 0) ∧
      A * (v.neg_log_sup_val a + m * v.to_fin_conversion (j (b v))) + v.neg_log_sup_val x ≤ A * v.neg_log_sup_val f + v.to_fin_conversion (x j₀) + ∑ t ∈ T, max (-v.to_fin_conversion (c t)) 0) :
    A * E291425.ht k f ≤ A * E291425.ht k a + A * m * ∑ᶠ v, implies_loc (j (b v)) (u (b v)) v + E291425.ht k x + (A * m + 1) * ∑ t ∈ T, (degree_2 k (c t) : ℤ) + A * m * fiber_card k J x := by
  classical
  have f1 : (Function.support fun v => implies_loc (j (b v)) (u (b v)) v).Finite :=
    (finite_iUnion fun β => (nonzero_valuation_set_finite (k := k) (j β)).union (finite_iUnion fun i => nonzero_valuation_set_finite (k := k) (u β i))).subset fun v m => mem_iUnion.2 ⟨b v, by
      by_contra n
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_not] at n
      exact m (by simp only [implies_loc, n.1, n.2, ↓reduceIte, neg_zero, sub_zero])⟩
  have f2 : {v : surjective_valuation_structure k E | ¬ exists_nonvanishing_homogeneous J v.val x}.Finite := Finite.subset (hasFiniteSupport_val_sub_eval (k := k) x (x j₀)) fun v m z =>
    m ⟨j₀, hj, fun i => by rw [v.maps_to_val_eq x0, sub_eq_zero.1 z]; exact v.val_of_apply_le_val_of x i⟩
  obtain ⟨S, ⟨s1, s2⟩, ⟨main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩, hypotheses_implication_chain⟩ := (((lie_tangent_space (hasFiniteSupport_val_sub_eval (k := k) f 1)).and (lie_tangent_space (hasFiniteSupport_val_sub_eval (k := k) a 1))).and (((lie_tangent_space f1).and (lie_tangent_space (hasFiniteSupport_val_sub_eval (k := k) x (x j₀)))).and
    ((eventually_all_finset T).2 fun t _ => lie_tangent_space (hasFiniteSupport_max_neg_val (k := k) (c t))))).exists
  have e : ∑ t ∈ T, (degree_2 k (c t) : ℤ) = ∑ v ∈ S, ∑ t ∈ T, max (-v.to_fin_conversion (c t)) 0 := (Finset.sum_congr rfl fun t m => (finsum_neg_val_eq (c t)).symm.trans (hypotheses_implication_chain t m)).trans Finset.sum_comm
  have q : (∑ v ∈ S, if ¬ exists_nonvanishing_homogeneous J v.val x then 1 else 0 : ℤ) ≤ fiber_card k J x := by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    exact Int.ofNat_le.2 (ncard_le_ncard (fun v m => (Finset.mem_filter.1 m).2) f2)
  have p : (0 : ℤ) ≤ A * m := by positivity
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left q p) _)
  rw [ht_eq_finsum_val_sub_eval f 1, ht_eq_finsum_val_sub_eval a 1, ht_eq_finsum_val_sub_eval x (x j₀), s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains, e]
  simp only [Finset.mul_sum S, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have g_at_base : ∀ t ∈ T, 0 ≤ max (-v.to_fin_conversion (c t)) 0 := fun _ _ => le_max_right _ _
  have g : -v.to_fin_conversion (j (b v)) ≤ implies_loc (j (b v)) (u (b v)) v + ∑ t ∈ T, max (-v.to_fin_conversion (c t)) 0 + if ¬ exists_nonvanishing_homogeneous J v.val x then 1 else 0 := by
    have := Finset.sum_nonneg g_at_base
    unfold implies_loc
    split_ifs with y y' <;> try omega
    obtain ⟨t, m, w⟩ : ∃ t ∈ T, v.to_fin_conversion (c t) < 0 := by
      by_contra! n
      exact y.elim fun i z => z ((h v).1 n (by tauto) i)
    have := Finset.single_le_sum g_at_base m
    omega
  have := mul_le_mul_of_nonneg_left g p
  have := (h v).2
  rw [v.valuation_zero_eq_zero_valuation_log_properties]
  linarith
end forall_transfer
theorem fin {A m C C' g h h' n : ℕ} {f a x l : ℤ} {ε z : ℝ} (e_two_arg_function : 0 < A) (m0 : 0 < m) (e : 1 ≤ ε * A) (x0 : 0 ≤ x) (hh : h' ≤ h) (c : m * C + m + 1 ≤ C')
    (h1 : A * f ≤ A * a + A * m * l + x + (A * m + 1) * (h : ℤ) + A * m * n) (h2 : (l : ℝ) ≤ ε / m * z + C * (g + h')) : (f : ℝ) ≤ m * n + a + ε * (x + z) + C' * (g + h) := by
  have A1 : (1 : ℝ) ≤ A := by exact_mod_cast e_two_arg_function
  have m1 : (0 : ℝ) < m := by exact_mod_cast m0
  have h1 : (A * f : ℝ) ≤ A * a + A * m * l + x + (A * m + 1) * h + A * m * n := by exact_mod_cast h1
  have hh : (h' : ℝ) ≤ h := by exact_mod_cast hh
  have c : (m * C + m + 1 : ℝ) ≤ C' := by exact_mod_cast c
  have h3 : (m * l : ℝ) ≤ ε * z + m * C * (g + h) := by
    have := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right hh _) C.cast_nonneg) _)) m1.le
    rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ m1.ne', ← mul_assoc] at this
  have h4 := mul_le_mul_of_nonneg_right e (Int.cast_nonneg (R := ℝ) x0)
  have h5 := mul_le_mul_of_nonneg_right A1 h.cast_nonneg
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h3 A.cast_nonneg
  have h7 := mul_le_mul_of_nonneg_right c (add_nonneg g.cast_nonneg h.cast_nonneg)
  have z_sub_x_ne_zero : (0 : ℝ) ≤ (m + 1) * g := by positivity
  have h_sub_ne_zero : (f : ℝ) ≤ a + (ε * z + m * C * (g + h)) + ε * x + (m + 1) * h + m * n := le_of_mul_le_mul_left (by linarith) (zero_lt_one.trans_le A1)
  linarith

theorem height_bound_from_derivations_assembly (valuation_bound_deriv : valuation_height_framework.valuation_bound_from_derivations_valuation_height_framework) (compact_set_of_matrices : valuation_height_framework.jordan_decomposition_limit) (valuation_comap_is_equiv_valuation_power_discriminant_bounds : valuation_height_framework.valuation_subring_correspondence_valuation_height_framework) (h_derivation_sum_bound : valuation_height_framework.derivation_sum_height_bound) : valuation_height_framework.height_bound_from_derivations_valuation_height_framework := by
  classical
  intro Ω R _ _ _ _ n z D co ι α _ _ J x j₀ hj x0 m m0 a a0 s f hf ε e0
  obtain ⟨A, hA⟩ := exists_nat_gt ε⁻¹
  have e_two_arg_function : 0 < A := Nat.cast_pos.1 ((inv_pos.2 e0).trans hA)
  have : Nonempty α := (Function.ne_iff.1 a0).nonempty
  have : Nonempty ι := ⟨j₀⟩
  choose U T hU using fun i => exp_linear_map (Ω := Ω) compact_set_of_matrices J x (fun β : {u : Fin n → R // normalized_jacobian_ratio D u ≠ 0} => β.1) (f i ^ A * x j₀)
    (fun β (q : α × ι) => (a q.1 * normalized_jacobian_ratio D β.1 ^ m) ^ A * x q.2) fun O o => by
      obtain ⟨u, u0, u1, primrec_snd_unpair⟩ := valuation_bound_deriv Ω R n z D co ι α J x j₀ hj x0 m m0 a a0 (f i) (hf i) A e_two_arg_function O o
      obtain ⟨l, e⟩ := valuation_comap_exists_bound O a
      obtain ⟨l', e'⟩ := valuation_comap_exists_bound O x
      exact ⟨⟨u, u0⟩, u1, (l, l'), primrec_snd_unpair.trans_eq (by simp only [e, e', map_mul, map_pow])⟩
  obtain ⟨G₀, T₀, C, H⟩ := h_derivation_sum_bound Ω R n z D co (Σ i, U i) (fun β => β.2.1.1) (fun β => β.2.1.2) (ε / m) (by positivity)
  obtain ⟨T', t0, t1⟩ : ∃ T' : Finset Ω, T₀ ⊆ T' ∧ ∀ i, T i ⊆ T' :=
    ⟨T₀ ∪ Finset.univ.biUnion T, Finset.subset_union_left, fun i => (Finset.subset_biUnion_of_mem T (Finset.mem_univ i)).trans Finset.subset_union_right⟩
  obtain ⟨G, g_at_base, g1⟩ := finite_set_contained_in_adjoin_units (((finite_range x).union ((finite_range a).union (finite_range f))).union ((T'.finite_toSet.image (algebraMap Ω R)).union
    ((finite_range fun β : Σ i, U i => normalized_jacobian_ratio D β.2.1.1).union (finite_range fun q : (Σ i, U i) × Fin n => q.1.2.1.1 q.2)))) G₀
  have nested_aeval_evaluation_map : ∀ i, x i ∈ good_data_structure_galois_lattice_torsion G := fun i => g1 _ (.inl (.inl ⟨i, rfl⟩))
  have ga : ∀ i, a i ∈ good_data_structure_galois_lattice_torsion G := fun i => g1 _ (.inl (.inr (.inl ⟨i, rfl⟩)))
  have product_at_index_definition : ∀ i, f i ∈ good_data_structure_galois_lattice_torsion G := fun i => g1 _ (.inl (.inr (.inr ⟨i, rfl⟩)))
  have gc : ∀ c ∈ T', algebraMap Ω R c ∈ good_data_structure_galois_lattice_torsion G := fun c m => g1 _ (.inr (.inl ⟨c, m, rfl⟩))
  have gj : ∀ i, ∀ β ∈ U i, normalized_jacobian_ratio D β.1 ∈ good_data_structure_galois_lattice_torsion G := fun i β m => g1 _ (.inr (.inr (.inl ⟨⟨i, β, m⟩, rfl⟩)))
  have unit_determinant_in_group : ∀ i, ∀ β ∈ U i, ∀ j, β.1 j ∈ good_data_structure_galois_lattice_torsion G := fun i β m j => g1 _ (.inr (.inr (.inr ⟨(⟨i, β, m⟩, j), rfl⟩)))
  refine ⟨G, T', m * C + m + 1, fun k E _ _ _ _ _ _ p hp => ?_⟩
  obtain ⟨-, p1, pm, pp, sum_of_coefficients⟩ := hom hp
  have n1 := ht_nonneg_height_degree_bounds_3 (k := k) (p ∘ x)
  rcases eq_or_ne (p ∘ f) 0 with pair_zero_eq_eq | pair_zero_eq_eq
  · have n1 : (0 : ℝ) ≤ E291425.ht k (p ∘ x) := Int.cast_nonneg n1
    have real_combined_power_bound : (0 : ℝ) ≤ E291425.ht k (p ∘ a) := Int.cast_nonneg (ht_nonneg_height_degree_bounds_3 _)
    simp only [pair_zero_eq_eq, E291425.ht, eval_zero_eq_zero, neg_zero, finsum_zero, Int.cast_zero] at n1 real_combined_power_bound ⊢
    positivity
  have : ∀ v : surjective_valuation_structure k E, ∃ β : Σ i, U i, ((∀ t ∈ T', 0 ≤ v.to_fin_conversion (p (algebraMap Ω R t))) → exists_nonvanishing_homogeneous J v.val (p ∘ x) → ∀ i, v.to_fin_conversion (p (β.2.1.1 i)) = 0) ∧
      A * (v.neg_log_sup_val (p ∘ a) + m * v.to_fin_conversion (p (normalized_jacobian_ratio D β.2.1.1))) + v.neg_log_sup_val (p ∘ x) ≤ A * v.neg_log_sup_val (p ∘ f) + v.to_fin_conversion (p (x j₀)) + ∑ t ∈ T', max (-v.to_fin_conversion (p (algebraMap Ω R t))) 0 := fun v => by
    obtain ⟨i, i0, choice_I2_lower_bound⟩ := v.exists_max_val_eq_eval pair_zero_eq_eq
    obtain ⟨O, e⟩ := swap_sum_components valuation_comap_is_equiv_valuation_power_discriminant_bounds hp v.val
    obtain ⟨β, index_three, box_power, c, c1, q, w⟩ := hU i O
    refine ⟨⟨i, β, index_three⟩, fun y o j => ?_, ?_⟩
    · have := box_power (fun c m => by
        rw [← O.valuation_le_one_iff, ← map_one O.valuation, e _ (gc c (t1 i m)) _ (one_mem _), p1, map_one]
        exact v.zero_iff_val_le_one.1 (v.le_valuation_iff_general.2 (.inr (y c (t1 i m))))) (o.imp fun l w => ⟨w.1, fun l' => (e _ (nested_aeval_evaluation_map l') _ (nested_aeval_evaluation_map l)).2 (w.2 l')⟩) j
      rw [← map_one O.valuation] at this
      have := le_antisymm ((e _ (unit_determinant_in_group i β index_three j) _ (one_mem _)).1 this.le) ((e _ (one_mem _) _ (unit_determinant_in_group i β index_three j)).1 this.ge)
      rw [surjective_valuation_structure.to_fin_conversion, this, p1, map_one, WithZero.log_one, neg_zero]
    have c2 : algebraMap Ω R c ∈ good_data_structure_galois_lattice_torsion G := c1.elim (fun u => by rw [u, map_one]; exact one_mem _) fun u => gc c (t1 i u)
    have matrix_divisibility_implies_subspace_preservation : -v.to_fin_conversion (p (algebraMap Ω R c)) ≤ ∑ t ∈ T', max (-v.to_fin_conversion (p (algebraMap Ω R t))) 0 := c1.elim
      (fun u => by rw [u, map_one, p1, v.valuation_zero_eq_zero_valuation_log_properties]; exact Finset.sum_nonneg fun _ _ => le_max_right _ _) fun u => (le_max_left _ _).trans
        (Finset.single_le_sum (f := fun t => max (-v.to_fin_conversion (p (algebraMap Ω R t))) 0) (fun _ _ => le_max_right _ _) (t1 i u))
    have aeval_ring_hom_transcendence_composite_result := pow_mem (gj i β index_three) m
    have j_cusp_form_discriminant_decay := mul_mem (ga q.1) aeval_ring_hom_transcendence_composite_result
    have h_main_implication := mul_mem (pow_mem j_cusp_form_discriminant_decay A) (nested_aeval_evaluation_map q.2)
    have w := (e _ (mul_mem (pow_mem (product_at_index_definition i) A) (nested_aeval_evaluation_map j₀)) _ (mul_mem c2 h_main_implication)).1 w
    rw [pm _ (pow_mem (product_at_index_definition i) A) _ (nested_aeval_evaluation_map j₀), pp _ (product_at_index_definition i), pm _ c2 _ h_main_implication, pm _ (pow_mem j_cusp_form_discriminant_decay A) _ (nested_aeval_evaluation_map q.2), pp _ j_cusp_form_discriminant_decay, pm _ (ga q.1) _ aeval_ring_hom_transcendence_composite_result, pp _ (gj i β index_three)] at w
    have := valuation_inequality_from_power_bound v (a := p ∘ a) (x := p ∘ x) i0 (sum_of_coefficients _ (nested_aeval_evaluation_map j₀) x0) e_two_arg_function w
    rw [← choice_I2_lower_bound]
    dsimp only at this ⊢
    linarith
  choose b hb using this
  have h1 := advance_and_pair hj (x := p ∘ x) (sum_of_coefficients _ (nested_aeval_evaluation_map j₀) x0) (p ∘ f) (p ∘ a) (fun β : Σ i, U i => p (normalized_jacobian_ratio D β.2.1.1)) (fun β => p ∘ β.2.1.1) T' (fun t => p (algebraMap Ω R t)) A m b hb
  rw [← Nat.cast_sum] at h1
  exact fin e_two_arg_function m0 ((inv_le_iff_one_le_mul₀' e0).1 hA.le) n1 (Finset.sum_le_sum_of_subset t0) le_rfl h1 (H k E p (mono hp g_at_base) b)
end valuation_height_framework.unit_group_valuation_control
