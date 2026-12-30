"""What the article takes from Part VIII: the bounds for elastic moduli that increase during creep.

The technical paper writes them with integrals over a body and proves them for finite elements.
The article writes the sums of the proof, with the letters of its other sections.
"""

from __future__ import annotations

EQUATIONS = {
    "eq:rate": r"S_i(t) \, \dot{\sigma}_i + \dot{c}_i + \dot{p}_i + \dot{m}_i = Y_i \dot{u} ,",
    "eq:back": r"\dot{X}_i = H_i(t) \, \dot{p}_i .",
    "eq:flow": r"\zeta_i = \sigma_{y,i}^{\max} \, \overline{\dot{\hat{p}}}_i "
    r"- (\hat{\sigma}_i - \hat{X}_i) : \dot{\hat{p}}_i \geq 0 .",
    "eq:evolving": r"D_w(T) \leq \frac{1}{k} \left[ \int_0^T \sum_i \varphi_i \, "
    r"(\Phi_i^D + \zeta_i) \, dt + \mathcal{W}_0(\hat{\sigma} - \sigma) + \mathcal{H}_0 \right] .",
    "eq:growth": r"\frac{d}{dt} \, \frac{1}{2} \, x_i : S_i x_i "
    r"= x_i : S_i \dot{x}_i + \frac{1}{2} \, x_i : \dot{S}_i x_i "
    r"\leq x_i : S_i \dot{x}_i .",
    "eq:steady": r"D_w(T) \leq \frac{1}{k} \left[ T \sum_i \varphi_i \, \Phi_i^D "
    r"+ \mathcal{W}_0(\hat{\sigma} - \sigma_0) + \mathcal{H}_0 \right] .",
}
