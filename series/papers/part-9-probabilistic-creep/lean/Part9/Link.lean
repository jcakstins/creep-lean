module

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The unknown link between creep rate and ductility

The creep rate scatters from cast to cast by a factor with the distribution `P`, the ductility has
the distribution `D`. Both are known. The link between them is not: it may be any distribution of
the pairs with these two margins. The creep strain at a location is a function `G` of the factor
that never falls. The location fails if the creep strain reaches the ductility.

| Part | Content |
|---|---|
| D | the highest failure probability for any link, and the correlation of a link that attains it |

`D1` and `D2` are known mathematics (Makarov 1981, Rüschendorf 1982) for a new purpose.

Status: every statement here is **proved** (no `sorry`). -/

@[expose] public section

open Set MeasureTheory Filter Topology

namespace Part9

/-- What a strain level `x` is worth: the chance that the creep strain is above it, plus the chance
that the ductility is not. -/
noncomputable def levelRisk (P D : Measure ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  P.real {a | x < G a} + D.real (Iic x)

/-- **The limit for any link**: the lowest risk of a strain level, or one if that is less. -/
noncomputable def riskLimit (P D : Measure ℝ) (G : ℝ → ℝ) : ℝ := min 1 (⨅ x, levelRisk P D G x)

theorem levelRisk_nonneg (P D : Measure ℝ) (G : ℝ → ℝ) (x : ℝ) : 0 ≤ levelRisk P D G x :=
  add_nonneg measureReal_nonneg measureReal_nonneg

theorem riskLimit_nonneg (P D : Measure ℝ) (G : ℝ → ℝ) : 0 ≤ riskLimit P D G :=
  le_min zero_le_one (Real.iInf_nonneg (levelRisk_nonneg P D G))

theorem riskLimit_le (P D : Measure ℝ) (G : ℝ → ℝ) (x : ℝ) :
    riskLimit P D G ≤ levelRisk P D G x :=
  (min_le_right _ _).trans
    (ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact levelRisk_nonneg P D G y⟩ x)

/-- **D1 (a limit for any link).** `a` is the creep factor of a cast, `y` its ductility and `x` the
creep strain at a location, at most `G a`. `G` never falls. Whatever the link between `a` and `y`:
the failure probability is at most the risk of any strain level, and so at most the limit. If an
assessment with the creep factor `a₀` and the ductility `y₀` finds no failure, `G a₀ < y₀`, the
failure probability is at most the chance of a higher factor plus that of a lower ductility. -/
theorem failure_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a y x : Ω → ℝ} (ha : Measurable a) (hy : Measurable y) {G : ℝ → ℝ} (hG : Monotone G)
    (hx : ∀ ω, x ω ≤ G (a ω)) :
    (∀ l, μ.real {ω | y ω ≤ x ω} ≤ levelRisk (μ.map a) (μ.map y) G l) ∧
      μ.real {ω | y ω ≤ x ω} ≤ riskLimit (μ.map a) (μ.map y) G ∧
      ∀ a₀ y₀, G a₀ < y₀ →
        μ.real {ω | y ω ≤ x ω} ≤ μ.real {ω | a₀ < a ω} + μ.real {ω | y ω < y₀} := by
  have h1 : ∀ l, μ.real {ω | y ω ≤ x ω} ≤ levelRisk (μ.map a) (μ.map y) G l := fun l => by
    have h2 : {ω | y ω ≤ x ω} ⊆ a ⁻¹' {b | l < G b} ∪ y ⁻¹' Iic l := by
      intro ω hω
      rcases lt_or_ge l (G (a ω)) with h3 | h3
      · exact Or.inl h3
      · exact Or.inr (le_trans hω ((hx ω).trans h3))
    refine (measureReal_mono h2).trans ((measureReal_union_le _ _).trans (le_of_eq ?_))
    rw [levelRisk, map_measureReal_apply ha (measurableSet_lt measurable_const hG.measurable),
      map_measureReal_apply hy measurableSet_Iic]
  refine ⟨h1, le_min measureReal_le_one (le_ciInf h1), fun a₀ y₀ h0 => ?_⟩
  refine (measureReal_mono (s₂ := {ω | a₀ < a ω} ∪ {ω | y ω < y₀}) fun ω hω => ?_).trans
    (measureReal_union_le _ _)
  rcases lt_or_ge a₀ (a ω) with h3 | h3
  · exact Or.inl h3
  · exact Or.inr ((le_trans hω ((hx ω).trans (hG h3))).trans_lt h0)

/-- A **link** between two scattered quantities with the distributions `P` and `D`: a distribution
of the pairs that has `P` and `D` as its margins. -/
structure IsLink (γ : Measure (ℝ × ℝ)) (P D : Measure ℝ) : Prop where
  fst : γ.map Prod.fst = P
  snd : γ.map Prod.snd = D

/-- The failure probability under the link `γ`: the creep strain `G a` reaches the ductility. -/
noncomputable def failureProbability (γ : Measure (ℝ × ℝ)) (G : ℝ → ℝ) : ℝ :=
  γ.real {z | z.2 ≤ G z.1}

/-- **Spearman's rank correlation** of the link `γ`, for distributions `P` and `D` without steps: 12
times the mean product of the ranks, less 3. The rank of a value is the share of the casts that do
not exceed it. -/
noncomputable def rankCorrelation (γ : Measure (ℝ × ℝ)) (P D : Measure ℝ) : ℝ :=
  12 * ∫ z, P.real (Iic z.1) * D.real (Iic z.2) ∂γ - 3

/-- The value of a scattered quantity at the rank `u` between 0 and 1: the lowest value that the
share `u` of the casts does not exceed. -/
noncomputable def atRank (P : Measure ℝ) (u : ℝ) : ℝ := sInf {x | u ≤ P.real (Iic x)}

variable (P D : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure D]

theorem atRank_le_iff {u : ℝ} (hu : u ∈ Ioo 0 1) (x : ℝ) :
    atRank P u ≤ x ↔ u ≤ P.real (Iic x) := by
  simp only [atRank, ← ProbabilityTheory.cdf_eq_real]
  set F := ProbabilityTheory.cdf P with hF
  have hne : {x | u ≤ F x}.Nonempty :=
    ((ProbabilityTheory.tendsto_cdf_atTop P).eventually_const_lt hu.2).exists.imp fun _ => le_of_lt
  have hbdd : BddBelow {x | u ≤ F x} := by
    obtain ⟨b, hb⟩ := ((ProbabilityTheory.tendsto_cdf_atBot P).eventually_lt_const hu.1).exists
    refine ⟨b, fun x hx => ?_⟩
    by_contra h
    exact absurd (hx.trans (F.mono (not_le.1 h).le)) (not_le.2 hb)
  refine ⟨fun h => ?_, fun h => csInf_le hbdd h⟩
  refine le_trans ?_ (F.mono h)
  have h1 : Tendsto F (𝓝[>] sInf {x | u ≤ F x}) (𝓝 (F (sInf {x | u ≤ F x}))) :=
    (F.right_continuous _).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨w, hw, hwz⟩ := exists_lt_of_csInf_lt hne hz
  exact le_trans hw (F.mono hwz.le)

theorem monotoneOn_atRank : MonotoneOn (atRank P) (Ioo 0 1) := fun u hu v hv huv => by
  rw [atRank_le_iff P hu]
  exact huv.trans ((atRank_le_iff P hv _).1 le_rfl)

/-- The ranks from 0 to 1, spread evenly. -/
noncomputable def ranks : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure ranks := ⟨by simp [ranks]⟩

theorem aemeasurable_atRank : AEMeasurable (atRank P) ranks :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (monotoneOn_atRank P)

/-- Values at ranks that are spread evenly have the distribution of the population. -/
theorem map_atRank : ranks.map (atRank P) = P := by
  refine Measure.ext_of_Iic _ _ fun x => ?_
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_atRank P) measurableSet_Iic, ranks,
    Measure.restrict_apply' measurableSet_Ioo]
  have h1 : atRank P ⁻¹' Iic x ∩ Ioo 0 1 = Iic (P.real (Iic x)) ∩ Ioo 0 1 := by
    ext u
    exact and_congr_left fun hu => atRank_le_iff P hu x
  have h2 : (Ioo 0 (P.real (Iic x))) ⊆ Iic (P.real (Iic x)) ∩ Ioo 0 1 := fun u hu =>
    ⟨hu.2.le, hu.1, hu.2.trans_le measureReal_le_one⟩
  have h3 : Iic (P.real (Iic x)) ∩ Ioo 0 1 ⊆ Ioc 0 (P.real (Iic x)) := fun u hu => ⟨hu.2.1, hu.1⟩
  rw [h1]
  refine le_antisymm ((measure_mono h3).trans ?_) (le_trans ?_ (measure_mono h2))
  · simp
  · simp

/-- Where the distribution has no steps, the share of casts up to the value at rank `u` is `u`. -/
theorem real_Iic_atRank [NullSingletonClass P] {u : ℝ} (hu : u ∈ Ioo 0 1) :
    P.real (Iic (atRank P u)) = u := by
  refine le_antisymm ?_ ((atRank_le_iff P hu _).1 le_rfl)
  have h1 : P (Iio (atRank P u)) ≤ ENNReal.ofReal u := by
    rw [measurableSet_Iio.measure_eq_iSup_isCompact]
    refine iSup₂_le fun K hKA => iSup_le fun hK => ?_
    rcases K.eq_empty_or_nonempty with h | h
    · simp [h]
    · obtain ⟨x, hx, hmax⟩ := hK.exists_isGreatest h
      refine (measure_mono (t := Iic x) fun _ hy => hmax hy).trans ?_
      rw [← ofReal_measureReal]
      refine ENNReal.ofReal_le_ofReal (le_of_lt ?_)
      rw [← not_le, ← atRank_le_iff P hu, not_le]
      exact hKA hx
  rw [measureReal_def, ← Iio_ae_eq_Iic.measure_eq]
  exact ENNReal.toReal_le_of_le_ofReal hu.1.le h1

/-- **The partner of a rank** in the worst links. The highest `p` of the creep factors meet the
lowest `p` of the ductilities, in rising order. The other factors meet the other ductilities: up to
the rank `c` in falling order, above it in rising order. -/
noncomputable def partner (p c u : ℝ) : ℝ :=
  if u ≤ c then p + c - u else if u ≤ 1 - p then u + p else u - (1 - p)

theorem measurable_partner (p c : ℝ) : Measurable (partner p c) :=
  Measurable.ite measurableSet_Iic (by fun_prop)
    (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop))

/-- The part of the ranks where the partner is the measure preserving map `g` onto `t`. -/
theorem map_partner_part {p c : ℝ} {g : ℝ → ℝ} (hg : MeasurePreserving g) {s t : Set ℝ}
    (ht : MeasurableSet t) (hs : MeasurableSet s) (hst : s = g ⁻¹' t)
    (h : EqOn (partner p c) g s) :
    (volume.restrict s).map (partner p c) = volume.restrict t := by
  rw [Measure.map_congr ((ae_restrict_iff' hs).2 (ae_of_all _ h)), hst]
  exact (hg.restrict_preimage ht).map_eq

/-- The partners of ranks that are spread evenly are spread evenly. -/
theorem map_partner {p c : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hcp : c ≤ 1 - p) :
    ranks.map (partner p c) = ranks := by
  have h0 : ranks = volume.restrict (Ioc 0 1) := Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have h1 : volume.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioc 0 c) +
      volume.restrict (Ioc c (1 - p)) + volume.restrict (Ioc (1 - p) 1) := by
    rw [← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc hc hcp,
      ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc (hc.trans hcp) (by linarith)]
  have h2 : volume.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioc 0 p) +
      volume.restrict (Ioc p (p + c)) + volume.restrict (Ioc (p + c) 1) := by
    rw [← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc hp (by linarith),
      ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  have h3 := map_partner_part (p := p) (c := c) (s := Ioc 0 c) (t := Ico p (p + c))
    (Measure.measurePreserving_sub_left volume (p + c)) measurableSet_Ico measurableSet_Ioc
    (by ext u; simp only [mem_Ioc, mem_preimage, mem_Ico]; constructor <;> rintro ⟨h, h'⟩ <;>
          constructor <;> linarith)
    fun u hu => by simp [partner, hu.2]
  have h4 := map_partner_part (p := p) (c := c) (s := Ioc c (1 - p)) (t := Ioc (p + c) 1)
    (measurePreserving_add_right volume p) measurableSet_Ioc measurableSet_Ioc
    (by ext u; simp only [mem_Ioc, mem_preimage]; constructor <;> rintro ⟨h, h'⟩ <;>
          constructor <;> linarith)
    fun u hu => by simp [partner, not_le.2 hu.1, hu.2]
  have h5 := map_partner_part (p := p) (c := c) (s := Ioc (1 - p) 1) (t := Ioc 0 p)
    (measurePreserving_sub_right volume (1 - p)) measurableSet_Ioc measurableSet_Ioc
    (by ext u; simp only [mem_Ioc, mem_preimage]; constructor <;> rintro ⟨h, h'⟩ <;>
          constructor <;> linarith)
    fun u hu => by simp [partner, not_le.2 (hcp.trans_lt hu.1), not_le.2 hu.1]
  have hm := measurable_partner p c
  rw [h0, h1, Measure.map_add _ _ hm, Measure.map_add _ _ hm, h3, h4, h5, ← h1, h2,
    Measure.restrict_congr_set (Ico_ae_eq_Ioc (a := p) (b := p + c))]
  abel

/-- **The worst links**: the creep factor at the rank `u` meets the ductility at the partner of
`u`. -/
noncomputable def worstLink (p c : ℝ) : Measure (ℝ × ℝ) :=
  ranks.map fun u => (atRank P u, atRank D (partner p c u))

variable {G : ℝ → ℝ} {c : ℝ}

theorem aemeasurable_atRank_partner {p : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hcp : c ≤ 1 - p) :
    AEMeasurable (fun u => atRank D (partner p c u)) ranks := by
  refine AEMeasurable.comp_aemeasurable (g := atRank D) ?_ (measurable_partner p c).aemeasurable
  rw [map_partner hp hc hcp]
  exact aemeasurable_atRank D

/-- Each of the worst links is a link, and its failure probability is the limit. -/
theorem worstLink_spec (hG : Monotone G) (hc : 0 ≤ c) (hcp : c ≤ 1 - riskLimit P D G) :
    IsLink (worstLink P D (riskLimit P D G) c) P D ∧
      failureProbability (worstLink P D (riskLimit P D G) c) G = riskLimit P D G := by
  set p := riskLimit P D G with hp
  have hp0 : 0 ≤ p := riskLimit_nonneg P D G
  have hp1 : p ≤ 1 := min_le_left _ _
  have h1 := aemeasurable_atRank P
  have h2 := aemeasurable_atRank_partner D hp0 hc hcp
  have hlink : IsLink (worstLink P D p c) P D := by
    constructor
    · rw [worstLink, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        (h1.prodMk h2)]
      exact map_atRank P
    · rw [worstLink, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (h1.prodMk h2)]
      have h3 := AEMeasurable.map_map_of_aemeasurable (μ := ranks) (g := atRank D)
        (f := partner p c) (by rw [map_partner hp0 hc hcp]; exact aemeasurable_atRank D)
        (measurable_partner p c).aemeasurable
      rw [map_partner hp0 hc hcp, map_atRank] at h3
      exact h3.symm
  refine ⟨hlink, le_antisymm ?_ ?_⟩
  · have : IsProbabilityMeasure (worstLink P D p c) := by unfold worstLink; infer_instance
    have h3 := (failure_le (μ := worstLink P D p c) measurable_fst measurable_snd hG
      (x := fun z => G z.1) fun _ => le_rfl).2.1
    rwa [hlink.fst, hlink.snd] at h3
  · have hset : MeasurableSet {z : ℝ × ℝ | z.2 ≤ G z.1} :=
      measurableSet_le measurable_snd (hG.measurable.comp measurable_fst)
    have h3 : Ioo (1 - p) 1 ⊆ (fun u => (atRank P u, atRank D (partner p c u))) ⁻¹'
        {z : ℝ × ℝ | z.2 ≤ G z.1} := by
      intro u hu
      have hu0 : u ∈ Ioo 0 1 := ⟨by linarith [hu.1], hu.2⟩
      have h4 : partner p c u = u - (1 - p) := by
        simp [partner, not_le.2 (hcp.trans_lt hu.1), not_le.2 hu.1]
      have h5 : u - (1 - p) ∈ Ioo 0 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only [mem_preimage, mem_ofPred_eq, h4]
      rw [atRank_le_iff D h5]
      have h6 := riskLimit_le P D G (G (atRank P u))
      have h7 : P.real {a | G (atRank P u) < G a} ≤ P.real (Ioi (atRank P u)) :=
        measureReal_mono fun a ha => hG.reflect_lt ha
      have h8 := probReal_compl_eq_one_sub (μ := P) (measurableSet_Iic (a := atRank P u))
      rw [compl_Iic] at h8
      have h9 := (atRank_le_iff P hu0 _).1 le_rfl
      rw [levelRisk, ← hp] at h6
      linarith
    rw [failureProbability, worstLink, measureReal_def,
      Measure.map_apply_of_aemeasurable (h1.prodMk h2) hset]
    have h4 : ranks (Ioo (1 - p) 1) = ENNReal.ofReal p := by
      rw [ranks, Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left
        (Ioo_subset_Ioo_left (by linarith)), Real.volume_Ioo]
      congr 1
      ring
    calc p = (ranks (Ioo (1 - p) 1)).toReal := by rw [h4, ENNReal.toReal_ofReal hp0]
      _ ≤ _ := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h3)

/-- **D2 (the limit is attained).** For any two distributions there is a link for which the failure
probability is the limit. -/
theorem exists_worst_link (hG : Monotone G) :
    ∃ γ : Measure (ℝ × ℝ), IsLink γ P D ∧ failureProbability γ G = riskLimit P D G :=
  ⟨_, worstLink_spec P D hG le_rfl (sub_nonneg.2 (min_le_left _ _))⟩

/-- The mean product of a rank and its partner. -/
theorem integral_partner {p : ℝ} (hc : 0 ≤ c) (hcp : c ≤ 1 - p) (hp : 0 ≤ p) :
    ∫ u, u * partner p c u ∂ranks = (4 - 6 * p * (1 - p) - 2 * c ^ 3) / 12 := by
  have h1 : IntervalIntegrable (fun u => u * partner p c u) volume 0 c ∧
      ∫ u in 0..c, u * partner p c u = ∫ u in 0..c, ((p + c) * u - u ^ 2) := by
    have h : EqOn (fun u => (p + c) * u - u ^ 2) (fun u => u * partner p c u) (uIoc 0 c) := by
      intro u hu
      rw [uIoc_of_le hc] at hu
      simp only [partner, ite_eq_left hu.2]
      ring
    exact ⟨(Continuous.intervalIntegrable (by fun_prop) _ _).congr h,
      (intervalIntegral.integral_congr_ae (ae_of_all _ h)).symm⟩
  have h2 : IntervalIntegrable (fun u => u * partner p c u) volume c (1 - p) ∧
      ∫ u in c..(1 - p), u * partner p c u = ∫ u in c..(1 - p), (p * u + u ^ 2) := by
    have h : EqOn (fun u => p * u + u ^ 2) (fun u => u * partner p c u) (uIoc c (1 - p)) := by
      intro u hu
      rw [uIoc_of_le hcp] at hu
      simp only [partner, ite_eq_right (not_le.2 hu.1), ite_eq_left hu.2]
      ring
    exact ⟨(Continuous.intervalIntegrable (by fun_prop) _ _).congr h,
      (intervalIntegral.integral_congr_ae (ae_of_all _ h)).symm⟩
  have h3 : IntervalIntegrable (fun u => u * partner p c u) volume (1 - p) 1 ∧
      ∫ u in (1 - p)..1, u * partner p c u = ∫ u in (1 - p)..1, (u ^ 2 - (1 - p) * u) := by
    have h : EqOn (fun u => u ^ 2 - (1 - p) * u) (fun u => u * partner p c u)
        (uIoc (1 - p) 1) := by
      intro u hu
      rw [uIoc_of_le (by linarith)] at hu
      simp only [partner, ite_eq_right (not_le.2 (hcp.trans_lt hu.1)), ite_eq_right (not_le.2 hu.1)]
      ring
    exact ⟨(Continuous.intervalIntegrable (by fun_prop) _ _).congr h,
      (intervalIntegral.integral_congr_ae (ae_of_all _ h)).symm⟩
  have hi : ∀ (f : ℝ → ℝ) (a b : ℝ), Continuous f → IntervalIntegrable f volume a b :=
    fun f a b hf => hf.intervalIntegrable _ _
  have hl : ∀ k a b : ℝ, ∫ u in a..b, k * u = k * ((b ^ 2 - a ^ 2) / 2) := fun k a b => by
    rw [intervalIntegral.integral_const_mul k fun u => u, integral_id]
  rw [ranks, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (h1.1.trans h2.1) h3.1,
    ← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2, h3.2,
    intervalIntegral.integral_sub (hi _ _ _ (by fun_prop)) (hi _ _ _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ _ _ (by fun_prop)) (hi _ _ _ (by fun_prop)),
    intervalIntegral.integral_sub (hi _ _ _ (by fun_prop)) (hi _ _ _ (by fun_prop))]
  simp only [hl, integral_pow]
  norm_num
  ring

/-- The rank correlation of the worst links. -/
theorem rankCorrelation_worstLink [NullSingletonClass P] [NullSingletonClass D] {p : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hcp : c ≤ 1 - p) :
    rankCorrelation (worstLink P D p c) P D = 1 - 6 * p * (1 - p) - 2 * c ^ 3 := by
  have h1 := aemeasurable_atRank P
  have h2 := aemeasurable_atRank_partner D hp hc hcp
  have hmono : ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q], Monotone fun x => Q.real (Iic x) :=
    fun Q _ a b hab => measureReal_mono (Iic_subset_Iic.2 hab)
  have h3 : ∀ᵐ u ∂ranks, partner p c u ∈ Ioo (0 : ℝ) 1 := by
    refine ae_of_ae_map (measurable_partner p c).aemeasurable (p := fun v => v ∈ Ioo (0 : ℝ) 1) ?_
    rw [map_partner hp hc hcp]
    exact ae_restrict_mem measurableSet_Ioo
  have h4 : ∀ᵐ u ∂ranks, P.real (Iic (atRank P u)) * D.real (Iic (atRank D (partner p c u))) =
      u * partner p c u := by
    filter_upwards [h3, ae_restrict_mem measurableSet_Ioo] with u hu hu'
    rw [real_Iic_atRank P hu', real_Iic_atRank D hu]
  have h5 : Measurable fun z : ℝ × ℝ => P.real (Iic z.1) * D.real (Iic z.2) :=
    ((hmono P).measurable.comp measurable_fst).mul ((hmono D).measurable.comp measurable_snd)
  rw [rankCorrelation, worstLink, integral_map (h1.prodMk h2) h5.aestronglyMeasurable,
    integral_congr_ae h4, integral_partner hc hcp hp]
  ring

/-- **D3 (a positive correlation need not help).** The distributions have no steps, and `p` is the
limit. For every number `r` from `1 - 6 p (1 - p) - 2 (1 - p) ^ 3` to `1 - 6 p (1 - p)` there is a
link with the rank correlation `r` whose failure probability is the limit. -/
theorem worst_link_with_correlation [NullSingletonClass P] [NullSingletonClass D]
    (hG : Monotone G) {p r : ℝ} (hp : p = riskLimit P D G)
    (hr : 1 - 6 * p * (1 - p) - 2 * (1 - p) ^ 3 ≤ r) (hr' : r ≤ 1 - 6 * p * (1 - p)) :
    ∃ γ : Measure (ℝ × ℝ), IsLink γ P D ∧ failureProbability γ G = p ∧
      rankCorrelation γ P D = r := by
  have hp0 : 0 ≤ p := hp ▸ riskLimit_nonneg P D G
  have hp1 : p ≤ 1 := hp ▸ min_le_left _ _
  set q := (1 - 6 * p * (1 - p) - r) / 2 with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hc : 0 ≤ q ^ (1 / 3 : ℝ) := Real.rpow_nonneg hq0 _
  have hc3 : (q ^ (1 / 3 : ℝ)) ^ 3 = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]
    norm_num
  have hcp : q ^ (1 / 3 : ℝ) ≤ 1 - p := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (sub_nonneg.2 hp1) ?_
    rw [hc3, hq]
    linarith
  have h1 := worstLink_spec P D hG hc (hp ▸ hcp)
  refine ⟨worstLink P D p (q ^ (1 / 3 : ℝ)), hp ▸ h1.1, ?_, ?_⟩
  · have h2 := h1.2
    rw [← hp] at h2
    exact h2
  · rw [rankCorrelation_worstLink P D hp0 hc hcp, hc3, hq]
    ring

end Part9
