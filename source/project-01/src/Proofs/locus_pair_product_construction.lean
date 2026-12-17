module

public import Proofs.tensor_pairing_multiplicative

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
open weighted_family
variable {A B ι : Type} [Fintype ι] {c : ι → weighted_family A} {e : weighted_family (ι × A)}

theorem locus_construction_forward (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, chi_extended (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, e.step_integral (n i y) ≤ (c i).step_integral y)
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (r : ∀ q, (c q.1).X q.2 → e.X (g q))
    (hr : ∀ i y l, n i y (g ⟨i, l⟩) = r ⟨i, l⟩ (y l)) (trace_ball : ∀ l, ι → e.X l)
    (hbl : ∀ l, e.d l = 0 ∨ ∀ i j, trace_ball l i = trace_ball l j) (hn : ∀ i y l, (∀ l', g ⟨i, l'⟩ ≠ l) → n i y l = trace_ball l i) :
    e.Loc (main_existence_theorem_homogeneous_approximation_4 c) := by
  refine Loc.loc_criterion n hT hw (J := (Σ i, (c i).L) ⊕ e.L) (Sum.elim (fun q => e.d (g q)) e.d)
    (Sum.elim (fun q x x' => ∀ v, x' (some q) = some v → x (g q) = r q v)
      fun l x x' => (∀ q, g q = l → x' (some q) = none) → x l = trace_ball l (x' none)) ?_
    fun i y x => ⟨fun h => funext fun l => ?_, ?_⟩
  · rintro (q | l) x₁ x₂ x₁' x₂' h h'
    · exact congrArg₂ (fun (a : e.X (g q)) (o : Option _) => ∀ v, o = some v → a = r q v) (h (g q) rfl)
        (h' (some q) (hd q).symm)
    · refine congrArg₂ (· → ·) (forall_congr fun q => propext (imp_congr_right fun hq => ?_))
        (congrArg₂ (· = ·) (h l rfl) ?_)
      · rw [h' (some q) ((hd q).symm.trans (congrArg e.d hq))]
      · exact (hbl l).elim (fun h0 => congrArg (trace_ball l) (h' none h0.symm)) fun hb => hb _ _
  · by_cases hl : ∃ l', g ⟨i, l'⟩ = l
    · obtain ⟨l', rfl⟩ := hl
      exact (h (.inl ⟨i, l'⟩) _ (update_family_at_index_tensor_product_filtration y l')).trans (hr i y l').symm
    · refine (h (.inr l) fun ⟨j, l'⟩ hq => update_family_off_index y ?_ l').trans (hn i y l (not_exists.1 hl)).symm
      rintro rfl
      exact hl ⟨l', hq⟩
  · rintro rfl (⟨j, l⟩ | l)
    · intro v ratio_le_sum_cross
      by_cases hj : j = i
      · subst hj
        obtain rfl : y l = v := Option.some.inj ((update_family_at_index_tensor_product_filtration y l).symm.trans ratio_le_sum_cross)
        exact hr j y l
      · cases (update_family_off_index y hj l).symm.trans ratio_le_sum_cross
    · intro h
      exact hn i y l fun l' hl => by cases (update_family_at_index_tensor_product_filtration y l').symm.trans (h ⟨i, l'⟩ hl)

theorem locus_construction_inverse (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, chi_extended (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).step_integral y ≤ e.step_integral (n i y))
    (φ : (∀ l, e.X l) → ∀ o, (main_existence_theorem_homogeneous_approximation_4 c).X o)
    (hφ : ∀ o x x', (∀ l, e.d l = (main_existence_theorem_homogeneous_approximation_4 c).d o → x l = x' l) → φ x o = φ x' o)
    (hn : ∀ i y, φ (n i y) = pair_shift c i y) : (main_existence_theorem_homogeneous_approximation_4 c).Loc e := by
  refine Loc.matrix_property_by_entrywise_induction (fun ω => n ω.1) (fun ω => (c ω.1).T ω.2) hT
    (conjunctive_kernel_mem (main_existence_theorem_homogeneous_approximation_4 c).d (fun o x x' => x o = φ x' o) (fun o _ _ x x' h h' => ?_) fun _ _ => funext_iff)
    (fun ω x => by simp only [hn, pi_T_expand_sigma]) fun ω x y _ h => ?_
  · simp only [hφ o x x' h', h o rfl]
  · obtain rfl := (prop_indicator_ne_zero_iff.1 h).trans (hn _ _)
    exact (sigma_map_val_preserved y).trans_le (hw _ y)

theorem locus_restriction_zero_dimension (n : ∀ i, (∀ l, (c i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, chi_extended (x = n ω.1 y) * (c ω.1).T ω.2 y) (hw : ∀ i y, (c i).step_integral y ≤ e.step_integral (n i y))
    (g : (Σ i, (c i).L) → e.L) (hd : ∀ q, e.d (g q) = (c q.1).d q.2) (ρ : ∀ q, e.X (g q) → Option ((c q.1).X q.2))
    (hρ : ∀ i y l, ρ ⟨i, l⟩ (n i y (g ⟨i, l⟩)) = some (y l)) {l₀ : e.L} (h₀ : e.d l₀ = 0) :
    (main_existence_theorem_homogeneous_approximation_4 c).Loc (e.approximation_step_frobenius_approximation_convergence id Prod.fst e.d) := by
  classical
  refine locus_construction_inverse (e := e.approximation_step_frobenius_approximation_convergence id Prod.fst e.d) (fun i y => Sum.rec (n i y) fun _ => i) (fun ω x => ?_)
    (fun i y => (hw i y).trans (extension_projection_eq e id Prod.fst e.d (Sum.rec (n i y) fun _ => i)).ge)
    (fun x => Option.rec (x (.inr l₀)) fun q => if x (.inr (g q)) = q.1 then ρ q (x (.inl (g q))) else none)
    ?_ fun i y => (sigma_map_eq_iff _).2 ⟨rfl, fun j l hj => ite_eq_right hj.symm,
      fun l => (ite_eq_left rfl).trans (hρ i y l)⟩
  · refine (congrArg _ (hT ..)).trans ((mul_sum ..).trans (sum_congr rfl fun y _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((prop_indicator_and_mul _ _).symm.trans (congrArg chi_extended (propext ⟨fun h => funext ?_, ?_⟩)))
    · rintro (l | l)
      exacts [congrFun h.2 l, h.1 l]
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
  · rintro (_ | q) x x' h
    · exact h (.inr l₀) h₀
    · exact congrArg₂ (fun (i : ι) (v : e.X (g q)) => if i = q.1 then ρ q v else none) (h (.inr (g q)) (hd q))
        (h (.inl (g q)) (hd q))

theorem loc_indexed_family_criterion (idx : (∀ l, e.X l) → ι) (hi : ∀ x x', (∀ l, e.d l = 0 → x l = x' l) → idx x = idx x')
    (h : ∀ ω x, e.T ω x ≠ 0 → idx x = ω.1) : (e.approximation_step_frobenius_approximation_convergence id Prod.fst fun _ : Unit => 0).Loc e := by
  refine Loc.Loc_criterion_via_factorization (fun x l => x (.inl l)) (fun l _ _ h => h (.inl l) rfl)
    (fun x => chi_extended (x (.inr ()) = idx fun l => x (.inl l)))
    (kernel_well_defined_on_fiber.mem_2 (z := 0) fun _ _ _ _ h _ => by rw [h (.inr ()) rfl, hi _ _ fun l hl => h (.inl l) hl])
    (fun ω x => ?_) fun _ x _ => (extension_projection_eq e id Prod.fst (fun _ : Unit => 0) x).le
  by_cases h0 : e.T ω (fun l => x (.inl l)) = 0
  · exact (mul_eq_zero_of_right _ h0).trans (mul_eq_zero_of_right _ h0).symm
  · rw [h _ _ h0]
    exact congrArg (chi_extended · * _) (propext Unique.forall_iff)

section mul
variable {ι' : Type} [Fintype ι'] (a : ι → weighted_family A) (a' : ι' → weighted_family B)

def pair_product_construction : weighted_family ((ι × ι') × A × B) :=
  ((main_existence_theorem_homogeneous_approximation_4 a).mul (main_existence_theorem_homogeneous_approximation_4 a')).reindex_T fun ω => ((ω.1.1, ω.2.1), (ω.1.2, ω.2.2))

private def mul_index_map (p : ι × ι') (y : ∀ l, ((a p.1).mul (a' p.2)).X l) : ∀ l, (pair_product_construction a a').X l :=
  Sum.rec (pair_shift a p.1 fun l => y (.inl l)) (pair_shift a' p.2 fun l => y (.inr l))

private def pair_product_L_inclusion : (Σ p : ι × ι', ((a p.1).mul (a' p.2)).L) → (pair_product_construction a a').L
  | ⟨p, .inl l⟩ => .inl (some ⟨p.1, l⟩)
  | ⟨p, .inr l⟩ => .inr (some ⟨p.2, l⟩)

private theorem pair_product_T_formula (ω x) : (pair_product_construction a a').T ω x =
    ∑ y, chi_extended (x = mul_index_map a a' ω.1 y) * ((a ω.1.1).mul (a' ω.1.2)).T ω.2 y := by
  refine (congrArg₂ (· * ·) (pi_T_expand_sigma ..) (pi_T_expand_sigma ..)).trans
    ((sum_split_sum_type_circuit_complexity_encoding_2 (X := ((a ω.1.1).mul (a' ω.1.2)).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
  refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((prop_indicator_and_mul ..).symm.trans (congrArg chi_extended (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (l | l)
    exacts [congrFun h.1 l, congrFun h.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem pair_product_compat (p y) : (pair_product_construction a a').step_integral (mul_index_map a a' p y) = ((a p.1).mul (a' p.2)).step_integral y :=
  (mul_expectation (main_existence_theorem_homogeneous_approximation_4 a) (main_existence_theorem_homogeneous_approximation_4 a') _).trans ((congrArg₂ (· + ·) (sigma_map_val_preserved _) (sigma_map_val_preserved _)).trans (mul_expectation ..).symm)

private theorem pair_product_d_compat (q) : (pair_product_construction a a').d (pair_product_L_inclusion a a' q) = ((a q.1.1).mul (a' q.1.2)).d q.2 := by
  rcases q with ⟨p, l | l⟩ <;> rfl

theorem pair_product_is_local : (pair_product_construction a a').Loc (main_existence_theorem_homogeneous_approximation_4 fun p : ι × ι' => (a p.1).mul (a' p.2)) := by
  refine locus_construction_forward (mul_index_map a a') (pair_product_T_formula a a') (fun p y => (pair_product_compat a a' p y).le) (pair_product_L_inclusion a a')
    (pair_product_d_compat a a') (fun | ⟨_, .inl _⟩ => some | ⟨_, .inr _⟩ => some) ?_
    (fun | .inl none => Prod.fst | .inr none => Prod.snd | .inl (some _) => fun _ => none
         | .inr (some _) => fun _ => none) ?_ ?_
  · rintro p y (l | l)
    exacts [update_family_at_index_tensor_product_filtration _ l, update_family_at_index_tensor_product_filtration _ l]
  · rintro ((_ | q) | (_ | q))
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl, Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro ⟨i, i'⟩ y ((_ | ⟨j, l⟩) | (_ | ⟨j, l⟩)) h
    · rfl
    · exact update_family_off_index _ (by rintro rfl; exact h (.inl l) rfl) l
    · rfl
    · exact update_family_off_index _ (by rintro rfl; exact h (.inr l) rfl) l

theorem pair_product_loc_family_equiv : (main_existence_theorem_homogeneous_approximation_4 fun p : ι × ι' => (a p.1).mul (a' p.2)).Loc
    ((pair_product_construction a a').approximation_step_frobenius_approximation_convergence id Prod.fst (pair_product_construction a a').d) := by
  refine locus_restriction_zero_dimension (mul_index_map a a') (pair_product_T_formula a a') (fun p y => (pair_product_compat a a' p y).ge) (pair_product_L_inclusion a a')
    (pair_product_d_compat a a') (fun | ⟨_, .inl _⟩ => id | ⟨_, .inr _⟩ => id) ?_ (l₀ := .inl none) rfl
  rintro p y (l | l)
  exacts [update_family_at_index_tensor_product_filtration _ l, update_family_at_index_tensor_product_filtration _ l]

theorem pair_product_self_local : ((pair_product_construction a a').approximation_step_frobenius_approximation_convergence id Prod.fst fun _ : Unit => 0).Loc (pair_product_construction a a') :=
  loc_indexed_family_criterion (fun x => (x (.inl none), x (.inr none)))
    (fun _ _ h => Prod.ext (h (.inl none) rfl) (h (.inr none) rfl)) fun _ _ h => Prod.ext
      (not_not.1 fun hx => left_ne_zero_of_mul h (pi_T_zero_outside_support hx))
      (not_not.1 fun hx => right_ne_zero_of_mul h (pi_T_zero_outside_support hx))
end mul

section pi
variable {P : Type} [Fintype P] [DecidableEq P] (a : ι → weighted_family A)

def pi_product_construction (P : Type) [Fintype P] : weighted_family ((P → ι) × (P → A)) :=
  (weighted_family.Sub_prod fun _ : P => main_existence_theorem_homogeneous_approximation_4 a).reindex_T fun ω p => (ω.1 p, ω.2 p)

omit [DecidableEq P] in
private def pi_product_X_embedding (f : P → ι) (y : ∀ l, (weighted_family.Sub_prod fun p => a (f p)).X l) : ∀ l, (pi_product_construction a P).X l :=
  fun l => pair_shift a (f l.1) (fun l' => y ⟨l.1, l'⟩) l.2

omit [DecidableEq P] in
private theorem pi_product_T_formula (ω : (P → ι) × (P → A)) (x) : (pi_product_construction a P).T ω x =
    ∑ y, chi_extended (x = pi_product_X_embedding a ω.1 y) * (weighted_family.Sub_prod fun p => a (ω.1 p)).T ω.2 y := by
  classical
  refine (prod_congr rfl fun p _ => pi_T_expand_sigma a (ω.1 p, ω.2 p) fun l => x ⟨p, l⟩).trans ((Fintype.prod_sum _).trans ?_)
  refine Eq.symm (Fintype.sum_equiv (M := ℚ) (Equiv.piCurry fun p => (a (ω.1 p)).X) _ _ fun y => ?_)
  refine Eq.symm (prod_mul_distrib.trans (congrArg (· * _) ((prop_indicator_forall_prod _).symm.trans (congrArg chi_extended ?_))))
  exact propext ⟨fun h => funext fun l => congrFun (h l.1) l.2, fun h p => h ▸ rfl⟩

omit [DecidableEq P] in
private theorem pi_product_compat (f : P → ι) (y) : (pi_product_construction a P).step_integral (pi_product_X_embedding a f y) = (weighted_family.Sub_prod fun p => a (f p)).step_integral y :=
  (pi_expectation (fun _ : P => main_existence_theorem_homogeneous_approximation_4 a) (pi_product_X_embedding a f y)).trans
    ((sum_congr rfl fun p _ => sigma_map_val_preserved fun l' => y ⟨p, l'⟩).trans (pi_expectation (fun p => a (f p)) y).symm)

theorem pi_product_is_local : (pi_product_construction a P).Loc (main_existence_theorem_homogeneous_approximation_4 fun f : P → ι => weighted_family.Sub_prod fun p => a (f p)) := by
  refine locus_construction_forward (pi_product_X_embedding a) (pi_product_T_formula a) (fun f y => (pi_product_compat a f y).le)
    (fun q => ⟨q.2.1, some ⟨q.1 q.2.1, q.2.2⟩⟩) (fun _ => rfl) (fun _ => some) (fun f y l => update_family_at_index_tensor_product_filtration _ l.2)
    (fun | ⟨p, none⟩ => fun f => f p | ⟨_, some _⟩ => fun _ => none) ?_ ?_
  · rintro ⟨p, _ | q⟩
    exacts [Or.inl rfl, Or.inr fun _ _ => rfl]
  · rintro f y ⟨p, _ | ⟨j, l⟩⟩ h
    · rfl
    · exact update_family_off_index _ (fun hj => by obtain rfl : j = f p := hj; exact h ⟨p, l⟩ rfl) l
end pi

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.fiber_product_tensor_decomposition
