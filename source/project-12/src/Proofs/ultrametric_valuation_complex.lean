import Proofs.wronskian_scalar_properties
import Proofs.wronskian_symmetry_preservation
import Proofs.cross_ratio_valuation
import Proofs.derivation_valuation
import Proofs.complex_graph_reachability

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

def h_permutation_agree.ultrametric_flatness_existence_statement_valuation_derivation_core_2 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (b : Fin 4 → F) (X L : Γ) (drop_first_var_aeval : K),
  valuation_family_main_theorem.sub_equiv_inductive D b → valuation_respects_norm K S.base_valuation → Nonempty S.Dir → valuation_family_main_theorem.Flat S b X → valuation_family_main_theorem.valuation_level_and_approximation S b L →
  S.base_valuation (algebraMap K F drop_first_var_aeval) = L → ∃ c : K, ‖c‖ = 1 ∧ valuation_close_to_constant D b drop_first_var_aeval c S.base_valuation ∧ ∀ d, valuation_close_to_constant D b drop_first_var_aeval c (S.w d)

theorem finite_set_construction_valuation_derivation_core {F : Type} [Field F] (N : ℕ) (L : List F) : (bounded_integer_span_derivation_valuation_complex N L).Finite := by
  refine ((Set.Finite.pi' fun _ : Fin L.length => Set.finite_Icc (-(N : ℤ)) N).image
    fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F} {T T' : (F → F) → Set F}
theorem finite_root_set (a : Fin 4 → F) : (valuation_family_main_theorem.le_base D a).Finite := by
  refine (Set.finite_iUnion fun q : Fin 4 × Fin 4 => Set.toFinite
    ({a q.1, a q.1 ^ 8 + a q.2 ^ 8, a q.1 ^ 8 - a q.2 ^ 8, pairwise_wronskian D a q.1 q.2} : Set F)).subset ?_
  rintro g ⟨i, j, h⟩
  exact Set.mem_iUnion.2 ⟨(i, j), h⟩
def complex_with_smaller_threshold (C : Complex 2 K F D B T) (h : ∀ δ, T' δ ⊆ T δ) : Complex 2 K F D B T' where
  V := C.V
  finite := C.finite
  root := C.root
  S := C.S
  Edge := C.Edge
  symm := C.symm
  kinds x d := (C.kinds x d).imp id (Or.imp id fun ⟨n, hn, u, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ =>
    ⟨n, hn, u, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, fun g hg => ackermann_bound_by_A g (h _ hg)⟩)
  edge e e' he := ⟨(C.edge e e' he).1, (C.edge e e' he).2.imp fun _ b => ⟨b.1, fun g hg => b.2 g (h _ hg)⟩⟩
  conn := C.conn
def core_in_restricted_complex {C : Complex 2 K F D B T} (c : Core C) (h : ∀ δ, T' δ ⊆ T δ) : Core (complex_with_smaller_threshold C h) where
  core := c.core
  up := c.up
  good_tuple_drop := c.good_tuple_drop
  height := c.height
  side := c.side
  full := c.full
  marks u hu hg := by
    obtain ⟨x, d, m⟩ := c.marks u hu hg
    exact ⟨x, d, fun g hg => m.1 g (h _ hg), m.2⟩
theorem valuation_of_algebra_map_eq (C : Complex 2 K F D B T) (k : K) (h : ∀ δ, algebraMap K F k ∈ T δ) (x : C.V) :
    (C.S x).base_valuation (algebraMap K F k) = (C.S C.root).base_valuation (algebraMap K F k) := by
  induction C.conn x with
  | refl => rfl
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    obtain ⟨len, -, b⟩ := (C.edge _ _ s).2
    have g23_has_valuation_one : log_cubed_bound ((C.S z).w d' (algebraMap K F k)) = log_cubed_bound ((C.S y).w d (algebraMap K F k)) -
      len * valuation_int_part ((C.S y).w d (algebraMap K F k)) := (b _ (h _)).2.1
    rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S y).size, (C.S z).size] at g23_has_valuation_one
    rw [← ih]
    rcases eq_or_ne (algebraMap K F k) 0 with e | e
    · simp [e]
    · have c1 := (C.S z).base_valuation.ne_zero_iff.2 e
      have matrix_divisibility_implies_subspace_preservation := (C.S y).base_valuation.ne_zero_iff.2 e
      exact le_antisymm ((lex_order_le_iff_lex_order_valuation_injectivity c1 matrix_divisibility_implies_subspace_preservation).2 (Or.inr ⟨g23_has_valuation_one, by rw [(C.S y).valuation_int_zero, (C.S z).valuation_int_zero]⟩))
        ((lex_order_le_iff_lex_order_valuation_injectivity matrix_divisibility_implies_subspace_preservation c1).2 (Or.inr ⟨g23_has_valuation_one.symm, by rw [(C.S y).valuation_int_zero, (C.S z).valuation_int_zero]⟩))
def max_weight_structure (D : Derivation K F F) (b : Fin 4 → F) (k : K) (w : Valuation F Γ) : Prop :=
  (∀ i j, w (pairwise_wronskian D b i j) ≤ w (algebraMap K F k * b 3 ^ 2)) ∧ ∃ i j, w (algebraMap K F k * b 3 ^ 2) ≤ w (pairwise_wronskian D b i j)
variable {b : Fin 4 → F} {k : K} {w w' : Valuation F Γ}
theorem max_weight_structure.valuation_tight_bound_equiv (h : max_weight_structure D b k w) (e : w'.IsEquiv w) : max_weight_structure D b k w' :=
  ⟨fun i j => (e _ _).2 (h.1 i j), h.2.imp fun _ z => z.imp fun _ z => (e _ _).2 z⟩
theorem max_weight_structure.pair_sup (h : max_weight_structure D b k w) (h0 : b 3 ≠ 0) (h3 : w (b 3) = norm_sup w b) : pair_sup D w b = w (algebraMap K F k) := by
  obtain ⟨h1, i, j, h2⟩ := h
  rw [derivation_valuation_complex.pair_sup, ← h3, div_eq_iff (pow_ne_zero 2 (w.ne_zero_iff.2 h0)), ← map_pow, ← map_mul]
  exact le_antisymm (Finset.sup_le fun q _ => h1 q.1 q.2) (h2.trans
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (i, j))))
theorem max_weight_structure.tight_bound_implies_k_nonzero (h : max_weight_structure D b k w) (s : valuation_family_main_theorem.sub_equiv_inductive D b) : k ≠ 0 := by
  rintro rfl
  exact s.coprime_quadruple_derivative_nonzero 0 1 (by decide) (by simpa using h.1 0 1)
theorem exists_tight_bound (S : complex_structure_derivation_valuation_complex 2 K F D) (h0 : b 3 ≠ 0) : ∃ k, max_weight_structure D b k S.base_valuation := by
  obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_max fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D b q.1 q.2)
  obtain ⟨k, hk⟩ := S.scale (pairwise_wronskian D b i j / b 3 ^ 2)
  rw [map_div₀, div_eq_iff (S.base_valuation.ne_zero_iff.2 (pow_ne_zero 2 h0)), ← map_mul] at hk
  exact ⟨k, fun i' j' => (h (i', j')).trans hk.le, i, j, hk.ge⟩
theorem bounded_by_norm_times (h0 : b 3 ≠ 0) (h3 : w (b 3) = norm_sup w b) (i j : Fin 4) : w (pairwise_wronskian D b i j / b 3 ^ 2) ≤ pair_sup D w b := by
  rw [map_div₀, map_pow, h3, derivation_valuation_complex.pair_sup, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (i, j))) le_rfl
end

variable {K F : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  {D : Derivation K F F}
theorem valuation_a3_and_squared (p1 : h_permutation_agree.valuation_subring_matrix_transfer) (p2 : h_permutation_agree.lie_adjoint_and_bilinear_forms) (S : complex_structure_derivation_valuation_complex 2 K F D) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (iota_pow_eight : ζ ^ 8 = -1) (hs : valuation_family_main_theorem.sub_equiv_inductive D a) (hd : Nonempty S.Dir) (hO : ∀ d, valuation_family_main_theorem.main_conjunction_structure D (S.w d) (S.δ d) a ζ X)
    {w : Valuation F Γ} (hw : w ∈ height_bound_system K (a 1 / a 3)) (he : S.base_valuation.IsEquiv w) :
    S.base_valuation (a 3) = norm_sup S.base_valuation a ∧ pair_sup D S.base_valuation a ^ 2 = X := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have up : ∀ d i, S.w d (a i) = norm_sup (S.w d) a → S.base_valuation (a i) = norm_sup S.base_valuation a := fun d i h => by
    obtain ⟨k, hk⟩ := max_valuation_attained_valuation_derivation_core_3 S.base_valuation a
    exact le_antisymm (each_entry_le_max_valuation _ _ _) (hk ▸ w_monotone_in_direction S d (h ▸ each_entry_le_max_valuation _ _ _))
  have h_weight_split_bound : ∀ m, S.base_valuation (a m) ≠ norm_sup S.base_valuation a → ∀ d i, i ≠ m → S.w d (a i) = norm_sup (S.w d) a := fun m h d i hi => by
    have := max_valuation_equals_global_max iota_pow_eight (p1 K F D _ _ a _ X (lt_one_implies_w_lt_one S d two_has_norm_lt_one) iota_pow_eight hs (hO d)).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (up d m (b.symm.trans this))).elim
  have t1 : S.base_valuation (a 1) = S.base_valuation (a 3) := by
    have := he.eq_one_iff_eq_one.2 (valuation_unit_sends_to_one hw)
    rwa [map_div₀, div_eq_one_iff_eq (S.base_valuation.ne_zero_iff.2 (hs.ne 3))] at this
  have h3 : S.base_valuation (a 3) = norm_sup S.base_valuation a := by_contra fun h => h (t1.symm.trans (up hd.some 1 (h_weight_split_bound 3 h _ 1 (by decide))))
  have all : ∀ m, S.base_valuation (a m) = norm_sup S.base_valuation a := fun m => by_contra fun h => by
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀, h_weight_split_bound m h d 1 (fun z => h (z ▸ t1.trans h3)), ← h_weight_split_bound m h d 3 (fun z => h (z ▸ h3)),
        div_self ((S.w d).ne_zero_iff.2 (hs.ne 3))]
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 hc).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨e, coroot_commutes_with_other_e⟩ := existence_of_vanishing_valuation_element K F D S ((finite_root_set (D := D) a).toFinset.erase 0) (Finset.notMem_erase _ _) hd
  have cmp : ∀ g ∈ valuation_family_main_theorem.le_base D a, S.w e g = S.base_valuation g := fun g hg => by
    rcases eq_or_ne g 0 with rfl | permuted_u_nonzero
    · simp
    · exact derivation_valuation_eq_base S e (coroot_commutes_with_other_e g (Finset.mem_erase.2 ⟨permuted_u_nonzero, (Set.Finite.mem_toFinset _).2 hg⟩))
  have c1 : ∀ i, S.w e (a i) = S.base_valuation (a i) := fun i => cmp _ ⟨i, i, Or.inl rfl⟩
  have matrix_divisibility_implies_subspace_preservation : norm_sup (S.w e) a = norm_sup S.base_valuation a := by simp only [norm_sup, c1]
  have four_element_fin_vector : ∀ i j, S.w e (pairwise_wronskian D a i j) = S.base_valuation (pairwise_wronskian D a i j) := fun i j => cmp _ ⟨i, j, Or.inr (Or.inr (Or.inr rfl))⟩
  have b := (p2 K F D _ _ a _ X (lt_one_implies_w_lt_one S e two_has_norm_lt_one) iota_pow_eight hs (hO e) fun i => by rw [c1, matrix_divisibility_implies_subspace_preservation, all]).2.1
  simp only [pair_sup, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector] at b ⊢
  exact ⟨h3, b⟩
omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem main_construction_valuation_derivation_core {V : Type} [Finite V] (S : V → complex_structure_derivation_valuation_complex 2 K F D) {b : Fin 4 → F} {l : K} (W : valuation_family_main_theorem.wronskian_linear_combination) (hf : derivation_kernel_condition D)
    (hc : transcendental_degree_one_with_rational_algebraic K F) (s : valuation_family_main_theorem.sub_equiv_inductive D b) (relative_measure_of_cell_submodule : l ≠ 0) (hN : ∀ x, valuation_respects_norm K (S x).base_valuation)
    (block_to_move_alt : ∀ w ∈ height_bound_system K (b 1 / b 3), ∃ x, (S x).base_valuation.IsEquiv w)
    (h : ∀ x, (∃ w ∈ height_bound_system K (b 1 / b 3), (S x).base_valuation.IsEquiv w) → (S x).base_valuation (b 3) = norm_sup (S x).base_valuation b ∧
      (∀ i j, (S x).base_valuation (pairwise_wronskian D b i j / b 3 ^ 2) ≤ (S x).base_valuation (algebraMap K F l)) ∧
      (S x).base_valuation (pairwise_wronskian D b 2 0 / (b 3 ^ 2 * algebraMap K F l) - b 0 / b 3 * (b 2 / b 3)) < 1) :
    mirror_pair_structure D (fun j => b j / b 3) l := by
  have le : ∀ g, (∀ x, (∃ w ∈ height_bound_system K (b 1 / b 3), (S x).base_valuation.IsEquiv w) → (S x).base_valuation g ≤ 1) → Le K (b 1 / b 3) g 1 :=
    fun g z => by simpa using bounded_valuation_cover_inequality S (c := 1) hN block_to_move_alt fun x hx => by simpa using z x hx
  refine ⟨hf, hc, predicate_preserved_under_div_fourth s, height_bound_under_conditions_valuation_derivation_core hf W (predicate_preserved_under_div_fourth s), div_self (s.ne 3), relative_measure_of_cell_submodule,
    fun i j => ⟨le _ fun x hx => ?_, le _ fun x hx => ?_⟩, bounded_valuation_cover_strict_bound S hN block_to_move_alt fun x hx => ?_⟩
  · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S x).base_valuation.ne_zero_iff.2 (s.ne 3))), (h x hx).1]
    exact each_entry_le_max_valuation _ _ _
  · rw [matrix_entry_ratio, div_fourth_coord b (s.ne 3), map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((S x).base_valuation.ne_zero_iff.2 ((map_ne_zero _).2 relative_measure_of_cell_submodule)))]
    exact (h x hx).2.1 j i
  · rw [matrix_entry_ratio, div_fourth_coord b (s.ne 3), div_div]
    exact (h x hx).2.2

theorem from_hypotheses_valuation_derivation_core (p1 : h_permutation_agree.valuation_subring_matrix_transfer) (p2 : h_permutation_agree.lie_adjoint_and_bilinear_forms) (sf : h_permutation_agree.ultrametric_flatness_existence_statement_valuation_derivation_core_2) (cubic_polynomial_log_height_main_inequality : h_permutation_agree.ratio_well_defined_under_hypotheses) (mv_poly_add_coeff : h_permutation_agree.permutation_agreement_data)
    (eval_shifted : h_permutation_agree.edge_constant_difference_prop) (shift_odd_indexed_linear_map : h_permutation_agree.weight_vector_difference_prop) : main_implication_c_valuation_derivation_core := by
  intro hR h_module_ext h_cond_2 W hP h_extend_poly_y K F _ _ _ _ _ _ D a ζ h2 hζ hf hc hW hs
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have iota_pow_eight : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → Fin 4 → F, b = fun i => valuation_family_main_theorem.flat_case_split (algebraMap K F ζ) i a := ⟨_, rfl⟩
  have valuation_sub_le_valuation_derivation_core : ∀ i, valuation_family_main_theorem.sub_equiv_inductive D (b i) := fun i => hb ▸ wronskian_cyclic_preservation iota_pow_eight (D.map_algebraMap ζ) hs i
  have index_three : b 0 = a := by rw [hb]; rfl
  have ms := height_bound_under_conditions_valuation_derivation_core hf W hs
  have hk : ∀ i, ∃ k, ∃ w ∈ height_bound_system K (b i 1 / b i 3), max_weight_structure D (b i) k w := fun i => by
    obtain ⟨C, ⟨c⟩, h1, -⟩ := hW {1, b i 1 / b i 3} (fun _ => {b i 1 / b i 3}) (Set.toFinite _) fun _ => Set.toFinite _
    obtain ⟨x, hx⟩ := galois_orbit_finiteness_3.exists_satisfying_predicate C c (fun x => (h1 x).2) (Or.inl rfl) (Or.inr rfl) (fun _ => rfl) fun z => by
      rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at z
      exact (valuation_sub_le_valuation_derivation_core i).coprime_quadruple_derivative_nonzero 3 1 (by decide)
        ((mul_eq_zero.1 z).resolve_left (pow_ne_zero 2 (inv_ne_zero ((valuation_sub_le_valuation_derivation_core i).ne 3))))
    obtain ⟨k, hk⟩ := exists_tight_bound (C.S x) ((valuation_sub_le_valuation_derivation_core i).ne 3)
    exact ⟨k, _, hx, hk⟩
  choose k w hw hz using hk
  obtain ⟨E, lift_to_zmod_p_pow, hE⟩ : ∃ E : Set F, E.Finite ∧ ∀ i j l, cross_ratio_quotient_valuation_derivation_core D (b i) (k i) j l ∈ E ∧ b i j / b i l ∈ E ∧
      la D a j l / algebraMap K F (k 0) ∈ E ∧ algebraMap K F (k i) ∈ E :=
    ⟨_, Set.finite_iUnion fun q : Fin 3 × Fin 4 × Fin 4 => Set.toFinite ({cross_ratio_quotient_valuation_derivation_core D (b q.1) (k q.1) q.2.1 q.2.2,
      b q.1 q.2.1 / b q.1 q.2.2, la D a q.2.1 q.2.2 / algebraMap K F (k 0), algebraMap K F (k q.1)} : Set F),
      fun i j l => ⟨Set.mem_iUnion.2 ⟨(i, j, l), Or.inl rfl⟩, Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inl rfl)⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inl rfl))⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inr rfl))⟩⟩⟩
  obtain ⟨C, ⟨c⟩, h1, h3, h4⟩ := hW (valuation_family_main_theorem.le_base D a ∪ Set.range fun q : Fin 3 × Fin 4 => b q.1 q.2)
    (fun δ => valuation_family_main_theorem.closure_set D δ a (algebraMap K F ζ) ∪ E) ((finite_root_set a).union (Set.finite_range _))
    fun _ => (finite_set_construction_valuation_derivation_core _ _).union lift_to_zmod_p_pow
  haveI := C.finite
  have hN := fun x => (h1 x).2
  have block_to_move_alt := fun i => h3 (b i 1) (Or.inr ⟨(i, 1), rfl⟩) (b i 3) (Or.inr ⟨(i, 3), rfl⟩)
  have hd : ∀ x, Nonempty (C.S x).Dir := fun x => ⟨c.up x⟩
  have ce := fun i => valuation_of_algebra_map_eq C (k i) fun _ => Or.inr (hE i 0 0).2.2.2
  have h_kronecker_lt_one : ∀ x {y : K}, ‖y‖ < 1 → (C.S x).base_valuation (algebraMap K F y) < 1 := fun x y h =>
    lt_of_not_ge fun z => h.not_ge (by simpa using (hN x 1 y).1 (by simpa using z))
  have triangular_map : ∀ {x y z : K}, ‖x - y‖ < 1 → ‖y - z‖ < 1 → ‖x - z‖ < 1 := fun h h' => by
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')
    rwa [sub_add_sub_cancel] at this
  have sub : ∀ δ, valuation_family_main_theorem.closure_set D δ a (algebraMap K F ζ) ⊆ valuation_family_main_theorem.closure_set D δ a (algebraMap K F ζ) ∪ E :=
    fun _ => Set.subset_union_left
  obtain ⟨X, -, hO | ⟨i, L, hF⟩⟩ := hP K F D a ζ _ (complex_with_smaller_threshold C sub) hζ hs ms Set.subset_union_left (core_in_restricted_complex c sub)
  · replace hO : ∀ x d, valuation_family_main_theorem.main_conjunction_structure D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F ζ) X := hO
    have color_branch_selection := block_to_move_alt 0
    have hw0 := hw 0
    have norm_nonneg_z := hz 0
    have h_e_eq_zero := fun j l => (hE 0 j l).2.1
    rw [index_three] at color_branch_selection hw0 norm_nonneg_z h_e_eq_zero
    obtain ⟨y, hy⟩ := color_branch_selection _ hw0
    have hX : ∀ x, (C.S x).base_valuation (algebraMap K F (k 0)) ^ 2 = X := fun x => by
      obtain ⟨g1, g2⟩ := valuation_a3_and_squared p1 p2 (C.S y) iota_pow_eight hs (hd y) (hO y) hw0 hy
      rw [ce, ← ce 0 y, ← (norm_nonneg_z.valuation_tight_bound_equiv hy).pair_sup (hs.ne 3) g1, g2]
    have mv : ∀ {sc_nnreal l_prime : Fin 4 → K} {v : Valuation F Γ}, (∀ y : K, ‖y‖ < 1 → v (algebraMap K F y) < 1) →
        valuation_bound_condition_valuation_derivation_core D a (k 0) sc_nnreal v → (∀ i, ‖sc_nnreal i - l_prime i‖ < 1) → valuation_bound_condition_valuation_derivation_core D a (k 0) l_prime v := fun boolean_component_weight h r i j hi hj => by
      convert Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h i j hi hj) (boolean_component_weight _ (r j))) (boolean_component_weight _ (r i)) using 2
      simp only [map_sub]; ring
    obtain ⟨⟨sc_nnreal, bound_on_bind_one_pow_lie_lattice_entry_bounds, t0, candidate_list⟩, h_log_height_bound_2⟩ := mv_poly_add_coeff K F D _ _ C {sc_nnreal : Fin 4 → K // sc_nnreal 3 = 0 ∧ sc_nnreal 0 = sc_nnreal 1 + sc_nnreal 2 ∧ ∀ i, ‖sc_nnreal i‖ ≤ 1}
      (fun x θ => valuation_bound_condition_valuation_derivation_core D a (k 0) θ.1 (C.S x).base_valuation ∧ ∀ d, valuation_bound_condition_valuation_derivation_core D a (k 0) θ.1 ((C.S x).w d))
      (fun e θ => valuation_bound_condition_valuation_derivation_core D a (k 0) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ∀ i, ‖θ.1 i - θ'.1 i‖ < 1)
      ⟨fun _ _ => by simp, fun h i => by rw [norm_sub_rev]; exact h i, fun h h' i => triangular_map (h i) (h' i)⟩
      (fun x _ _ h r => ⟨mv (fun _ => h_kronecker_lt_one x) h.1 r, fun d => mv (fun _ z => lt_one_implies_w_lt_one _ d (h_kronecker_lt_one x z)) (h.2 d) r⟩)
      (fun x => by
        obtain ⟨sc_nnreal, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := combined_hypotheses_imply_scalar_existence p1 p2 K F D (C.S x) a ζ X (k 0) h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
        exact ⟨⟨sc_nnreal, a1, a2, a3⟩, ⟨a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩, ackermann_bound_by_A⟩)
      fun e e' θ θ' he s s' => shift_odd_indexed_linear_map K F D _ _ C a (k 0) θ.1 θ'.1 e e' hs.ne h4 hN (fun _ i j => Or.inr (hE 0 i j).2.2.1)
        (fun _ i j => Or.inr (h_e_eq_zero i j)) θ.2.2.2 θ'.2.2.2 θ.2.1 θ'.2.1 θ.2.2.1 θ'.2.2.1 (fun q hq => max_valuation_equals_global_max iota_pow_eight
          (p1 K F D _ _ a _ X (lt_one_implies_w_lt_one _ e'.2 two_has_norm_lt_one) iota_pow_eight hs (hO e'.1 e'.2)).1 q.1 q.2 hq) he s s'
    have go := fun x => main_valuation_derivation_result p1 p2 existence_of_vanishing_valuation_element K F D (C.S x) a ζ X (k 0) sc_nnreal h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
      bound_on_bind_one_pow_lie_lattice_entry_bounds t0 candidate_list (h_log_height_bound_2 x).1 (h_log_height_bound_2 x).2
    obtain ⟨v, boolean_component_weight⟩ := IsAlgClosed.exists_pow_nat_eq (sc_nnreal 2 / sc_nnreal 1) (by norm_num : 0 < 8)
    obtain ⟨g1, -, -, -, g2⟩ := go y ⟨_, hw0, hy⟩
    obtain ⟨v1, v2, -⟩ := g2 v boolean_component_weight
    refine ⟨0, k 0 * sc_nnreal 1, main_construction_valuation_derivation_core C.S W hf hc hs (mul_ne_zero (norm_nonneg_z.tight_bound_implies_k_nonzero hs) fun z => by simp [z] at g1) hN color_branch_selection
      fun x hx => ⟨(go x hx).2.1 3, (go x hx).2.2.1, (go x hx).2.2.2.1⟩, Or.inl ⟨v, v1, v2, ?_, ?_⟩⟩ <;> rw [v1]
    · exact bounded_valuation_cover_strict_bound C.S hN color_branch_selection fun x hx => ((go x hx).2.2.2.2 v boolean_component_weight).2.2.1
    · exact bounded_valuation_cover_strict_bound C.S hN color_branch_selection fun x hx => ((go x hx).2.2.2.2 v boolean_component_weight).2.2.2
  · have tail_span := cubic_polynomial_log_height_main_inequality K F D a ζ _ (complex_with_smaller_threshold C sub) X L i h2 hζ hf hc hs ms Set.subset_union_left (core_in_restricted_complex c sub) hN hR h_module_ext h_cond_2
      hF (h_extend_poly_y K F D a ζ _ (complex_with_smaller_threshold C sub) hζ hs ms Set.subset_union_left (core_in_restricted_complex c sub) X i L hF)
    have e : valuation_family_main_theorem.flat_case_split (algebraMap K F ζ) i a = b i := by rw [hb]
    rw [e] at hF tail_span
    replace hF : ∀ x, valuation_family_main_theorem.Flat (C.S x) (b i) X ∧ valuation_family_main_theorem.valuation_level_and_approximation (C.S x) (b i) L := hF
    have s := valuation_sub_le_valuation_derivation_core i
    have ev_negation_identity := fun x => (C.S x).base_valuation.ne_zero_iff.2 (s.ne 3)
    have product_at_index_definition : ∀ x, (∃ w ∈ height_bound_system K (b i 1 / b i 3), (C.S x).base_valuation.IsEquiv w) →
        (∀ j, (C.S x).base_valuation (b i j) = norm_sup (C.S x).base_valuation (b i)) ∧ pair_sup D (C.S x).base_valuation (b i) = L ∧
        (C.S x).base_valuation (b i 2 / b i 3 - 1) < 1 ∧ (C.S x).base_valuation (b i 0 / b i 3 - b i 1 / b i 3) < 1 := by
      rintro x ⟨w, hw, he⟩
      have t1 := he.eq_one_iff_eq_one.2 (valuation_unit_sends_to_one hw)
      rw [map_div₀, div_eq_one_iff_eq (ev_negation_identity x)] at t1
      obtain ⟨σ, hσ, -⟩ := (hF x).1.2.2.1.1
      obtain ⟨g1, g2⟩ := equal_valuations_and_small_diff_from_derivation _ D _ s.ne s.eq t1 σ hσ
      have unit_valuation_of_u3 := (hF x).2.1
      rw [valuation_family_main_theorem.transition_coefficient_ratio, min_pair_ratio, g1 0, g1 1, g1 2, g1 3, max_self, min_self, div_self (g1 3 ▸ ev_negation_identity x), div_one] at unit_valuation_of_u3
      exact ⟨g1, unit_valuation_of_u3, ratio_close_to_one_from_eighth_powers _ two_has_norm_lt_one s.ne s.eq g1 g2⟩
    obtain ⟨y, hy⟩ := block_to_move_alt i _ (hw i)
    have hL : ∀ x, (C.S x).base_valuation (algebraMap K F (k i)) = L := fun x => by
      obtain ⟨g1, g2, -⟩ := product_at_index_definition y ⟨_, hw i, hy⟩
      rw [ce, ← ce i y, ← ((hz i).valuation_tight_bound_equiv hy).pair_sup (s.ne 3) (g1 3), g2]
    obtain ⟨⟨m, m1⟩, hm⟩ := mv_poly_add_coeff K F D _ _ C {m : K // ‖m‖ = 1} (fun x θ => valuation_close_to_constant D (b i) (k i) θ.1 (C.S x).base_valuation)
      (fun e θ => valuation_close_to_constant D (b i) (k i) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ‖θ.1 - θ'.1‖ < 1)
      ⟨fun _ => by simp, fun h => by rwa [norm_sub_rev], triangular_map⟩
      (fun x _ _ h r j l a1 a2 a3 a_le_t_minus_invR_times_J_with_Q => by
        convert Valuation.map_add_lt _ (h j l a1 a2 a3 a_le_t_minus_invR_times_J_with_Q) (h_kronecker_lt_one x r) using 2
        rw [map_sub]; ring)
      (fun x => by
        obtain ⟨m, a1, a2, a3⟩ := sf K F D (C.S x) (b i) X L (k i) s (hN x) (hd x) (hF x).1 (hF x).2 (hL x)
        exact ⟨⟨m, a1⟩, a2, a3⟩)
      fun e e' θ θ' he s1 s2 => eval_shifted K F D _ _ C (b i) (k i) θ.1 θ'.1 e e' s.ne h4 hN (fun _ j l => Or.inr (hE i j l).1)
        (fun _ j l => Or.inr (hE i j l).2.1) θ.2.le θ'.2.le he s1 s2
    have m0 : m ≠ 0 := fun z => by simp [z] at m1
    have drop_first_var_aeval := (hz i).tight_bound_implies_k_nonzero s
    refine ⟨i, k i * m, ?_⟩
    rw [e]
    refine ⟨main_construction_valuation_derivation_core C.S W hf hc s (mul_ne_zero drop_first_var_aeval m0) hN (block_to_move_alt i) fun x hx => ?_,
      Or.inr ⟨⟨bounded_valuation_cover_strict_bound C.S hN (block_to_move_alt i) fun x hx => (product_at_index_definition x hx).2.2.1,
        bounded_valuation_cover_strict_bound C.S hN (block_to_move_alt i) fun x hx => (product_at_index_definition x hx).2.2.2⟩, tail_span⟩⟩
    obtain ⟨g1, g2, -⟩ := product_at_index_definition x hx
    have period_matrix_col0 : (C.S x).base_valuation (algebraMap K F m) = 1 := le_antisymm (by simpa using (hN x m 1).2 (by simp [m1]))
      (by simpa using (hN x 1 m).2 (by simp [m1]))
    have one : ∀ j, (C.S x).base_valuation (b i j / b i 3) = 1 := fun j => by rw [map_div₀, g1 j, ← g1 3, div_self (ev_negation_identity x)]
    refine ⟨g1 3, fun j l => ?_, ?_⟩
    · rw [map_mul, map_mul, period_matrix_col0, mul_one, hL, ← g2]; exact bounded_by_norm_times (s.ne 3) (g1 3) j l
    · have unit_valuation_of_u3 := hm x 0 2 (Or.inl rfl) (Or.inl rfl) (by rw [g1 0, g1 1, max_self]) (by rw [g1 2, g1 3, max_self])
      have := s.ne 0; have := s.ne 2; have := s.ne 3
      have := (map_ne_zero (algebraMap K F)).2 drop_first_var_aeval; have := (map_ne_zero (algebraMap K F)).2 m0
      rw [show pairwise_wronskian D (b i) 2 0 / (b i 3 ^ 2 * algebraMap K F (k i * m)) - b i 0 / b i 3 * (b i 2 / b i 3) =
        (cross_ratio_quotient_valuation_derivation_core D (b i) (k i) 0 2 - algebraMap K F m) * (b i 0 / b i 3) * (b i 2 / b i 3) / algebraMap K F m by
          rw [cross_ratio_quotient_valuation_derivation_core, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, period_matrix_col0, mul_one, mul_one, div_one]
      exact unit_valuation_of_u3

end bounded_height_framework.valuation_derivation_core
